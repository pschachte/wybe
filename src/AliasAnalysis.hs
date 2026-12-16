--  File     : AliasAnalysis.hs
--  Author   : Ting Lu, Zed(Zijun) Chen
--  Purpose  : Alias analysis for a single module
--  Copyright: (c) 2018-2019 Ting Lu.  All rights reserved.
--  License  : Licensed under terms of the MIT license.  See the file
--           : LICENSE in the root directory of this project.

{-# LANGUAGE LambdaCase #-}

module AliasAnalysis (
    AliasMapLocal, aliasSccBottomUp, currentAliasInfo,
    isAliasInfoChanged, updateAliasedByPrim, isArgUnaliased, isArgEscaped,
    isArgVarUsedOnceInArgs, DeadCells, updateDeadCellsByAccessArgs,
    assignDeadCellsByAllocArgs, refineForkBranch
    ) where

import           AST
import           Control.Monad
import           Data.Graph    (SCC(..))
import           Data.List     as List
import           Data.Map      as Map
import           Data.Set      as Set
import           Data.Maybe    as Maybe
import           Data.Tuple.Extra
import           Flow          ((|>))
import           Options       (LogSelection (Analysis))
import           PointsToGraph
import           Util
import           Config        (specialName2)
import Data.Maybe.HT (toMaybe)


--  BEGIN MAJOR DOC
-- # Reading the `AliasSummary` (interprocedural alias summaries)
--
-- Every compiled procedure in a final dump (`wybemk --log=FinalDump ...`, or
-- any final-dump test's expected output) carries an `AliasSummary` block:
--
-- ```
-- proc simpleMerge > public (1 calls)
-- 0: alias_fork1.simpleMerge<0>
-- simpleMerge(tl##0:mytree.tree, tr##0:mytree.tree, ?#result##0:mytree.tree)<{}; {}; {}>:
--   AliasSummary:
--     ExtReturn 2.Field 0 -> [ExtParam 0, ExtParam 1]
--     ExtReturn 2.Field 16 -> [ExtPhantom (ExtParam 0) (Field 16), ExtPhantom (ExtParam 1) (Field 16)]
--     ExtReturn 2.FieldIdent -> [ExtConst alias_fork1#constant#0]
-- ```
--
-- This section explains what the block means and what it guarantees.  The
-- data type is `ProcPTGSummary` (defined in the AST module). It is built by
-- `projectSummary` and applied at call sites by `instantiateSummary`, both below.
--
--
-- ## 1. The big picture
--
-- **The summary describes the aliasing a call to the procedure may
-- *introduce*. It is not the maximum aliasing that may hold after the call.**
--
-- The summary is a *transfer function*, not a state. When a caller reaches a
-- call, it already has its own points-to graph `G`, which records every
-- aliasing relation that holds before the call, including any aliasing among the
-- arguments. The call's effect is:
--
-- ```
-- G_after  =  G  ⊔  instantiate(summary, actual arguments)
-- ```
--
-- `⊔` is a pure union (`writeField`/`addVarNodes` only add edges, never remove
-- them). So the summary only needs to state what the callee *adds*.
-- Aliasing that already existed among the arguments stays in `G`, and the caller
-- combines it with the new edges. For example, if the summary says "the result
-- *is* parameter 0" and the caller knows parameter 0 already shares memory with
-- parameter 1, the caller concludes that the result shares memory with parameter
-- 1 too. The summary never has to say so.
--
-- The construction enforces this: the summary contains only facts the body
-- created.
--
-- * **Analysis starts from an edgeless graph.** Each input parameter is seeded
--   as its own distinct node with no field edges (`seedParam`). The summary
--   therefore never states anything about how the inputs relate to each other
--   on entry. That question ("is this argument unaliased?") is answered
--   separately, by the specialisation machinery: the
--   `InterestingCallProperties` and `MultiSpeczDepInfo` lines next to the
--   summary.
-- * **Reads do not produce entries.** When the body reads a field of an input
--   (`p.f`), the analysis invents a placeholder node for the unknown contents
--   (a *phantom*) and links `p.f -> phantom`. That edge only records structure
--   that already existed, so `projectSummary` deliberately leaves it out
--   (`isReadPlaceholder`). A getter like `x(p)` therefore contributes nothing
--   about `p` itself. Its only entry is the identity link from the result to the
--   memory it reads (see §3).
-- * **Every remaining edge was written by the body:** an `lpvm mutate`, a
--   constructor building a cell, a value moved into an output, a store into a
--   global, or the instantiated summary of a callee (which is itself "edges that
--   callee introduced").
--
-- The summary is a *may* summary, and the guarantee runs one way:
--
-- * **An entry means the call *may* introduce that aliasing.** Branches are
--   unioned. In `simpleMerge` above, `Field 0 -> [ExtParam 0, ExtParam 1]` means
--   the result's field 0 is `tl` on some paths and `tr` on others, not both at
--   once.
-- * **A missing entry means the call *definitely does not* introduce that
--   aliasing.** This is the guarantee the optimiser depends on. "No
--   aliasing" is what licenses destructive (in-place) update, so the analysis
--   only reports it when it is sure. Whenever it cannot model an operation, it
--   adds edges rather than dropping them (see §5).
--
-- An empty summary, `AliasSummary: []`, means that calling the procedure creates
-- no new sharing between anything the caller can see. Its outputs are fresh, or
-- are not pointers at all.
--
--
-- ## 2. Reading the syntax
--
-- Each line is one edge group:
--
-- ```
-- <source node>.<field> -> [<target node>, <target node>, ...]
-- ```
--
-- Read it as: *after the call, field `<field>` of `<source>` may point to any of
-- the targets.* `FieldIdent` is the exception (see below).
--
-- ### Nodes (`ExtNode`)
--
-- A summary can only refer to memory the caller can identify, so nodes are
-- named relative to the call boundary rather than by callee variable names.
--
-- - `ExtParam i`: The memory the *input* parameter `i` points to.
-- - `ExtReturn i`: The memory written to the *output* parameter `i`.
-- - `ExtGlobal <<r>>`: The memory held in global/resource `r`.
-- - `ExtConst c`: A statically allocated constant (a string literal, or a constant structure such as `node(empty, 0, empty)`). Such memory must never be updated in place.
-- - `ExtPhantom base f`: Existing memory that the body reached by reading field `f` of `base`. It has no name of its own, so it is named by the access path that reached it.
--
-- **Parameter numbering.** `i` is the position in the procedure's *full*
-- parameter list (inputs and outputs together) as printed in the header. In
-- `simpleMerge(tl, tr, ?#result)`, `tl` is 0, `tr` is 1 and `#result` is 2.
-- Whether a parameter is an input or an output decides whether it appears as
-- `ExtParam` or `ExtReturn`.
--
-- **Phantoms are depth-capped.** Phantom nesting is cut off at depth 1
-- (`collapsePhantom`), so `ExtPhantom (ExtParam 0) (Field 16)` stands for
-- "whatever `p0.16` points to, *and everything reachable below it*". Without the
-- cap, recursive procedures would never reach a fixpoint. The price is
-- precision: deep structure inside an argument is merged into one node.
--
-- ### Fields (`FieldKey`)
--
-- - `Field k`: The pointer stored at byte offset `k` of the source cell. Offsets come straight from `lpvm access`/`mutate`, so they include the adjustment for constructor tag bits and can be negative or odd, e.g. `Field (-1)` or `Field 7`.
-- - `FieldAny`: A field at an offset not known at compile time. It acts as a wildcard: a read of any `Field k` also sees `FieldAny`'s targets.
-- - `FieldIdent`: **Not a field.** `X.FieldIdent -> [Y, ...]` means *X may be the same memory as Y*: the output is a pointer to Y itself, not a cell containing a pointer to Y. Only `ExtReturn` sources carry it.
--
--
-- ## 3. The patterns you will see
--
-- **Pass-through: the output *is* an input.**
--
-- ```
-- updateX(p1, ?p2):            # ?p2 = p1 on some path
--   AliasSummary:
--     ExtReturn 1.FieldIdent -> [ExtParam 0]
-- ```
--
-- The call may make `p2` refer to the same memory as `p1`. A caller must not
-- update one in place while the other is live.
--
-- **Embedding: an input is stored inside the output.**
--
-- ```
-- ExtReturn 2.Field 0 -> [ExtParam 0, ExtParam 1]
-- ```
--
-- The result is a new cell whose field 0 holds `tl` or `tr`. The result is
-- distinct from both inputs, but they now share structure through it.
--
-- **Interior sharing: the output shares a sub-structure of an input.**
--
-- ```
-- ExtReturn 2.Field 16 -> [ExtPhantom (ExtParam 0) (Field 16), ...]
-- ```
--
-- The result's field 16 holds whatever `tl`'s field 16 held (e.g. its right
-- subtree). A getter (`?out = in.field`) appears as
-- `ExtReturn i.FieldIdent -> [ExtPhantom (ExtParam j) (Field k)]`: the output
-- *is* that interior memory.
--
-- **Constants.**
--
-- ```
-- ExtReturn 2.FieldIdent -> [ExtConst alias_fork1#constant#0]
-- ```
--
-- On some path the result is a static constant. The caller must treat it as
-- shared and must not update it in place.
--
-- **Non-destructive update (setters, `lpvm mutate`).**
--
-- ```
-- upper_right(#rec, ?#rec', #field):
--   AliasSummary:
--     ExtParam 0.Field 8 -> [ExtParam 2]
--     ExtReturn 1.Field 8 -> [ExtParam 2]
--     ExtReturn 1.FieldIdent -> [ExtParam 0]
-- ```
--
-- This is how a field update (copy `#rec`, set field 8) is summarised. The
-- analysis has to be sound for both ways the procedure may be compiled: as a
-- copy, and as an update in place in a specialisation where `#rec` is known to
-- be unaliased. It therefore models the new record as *possibly the same memory
-- as the old one* (the `FieldIdent` line). It also records that the old record's
-- field 8 may now point to `#field` (the `ExtParam 0` line). This is still
-- aliasing the call may introduce: for the in-place version it is exactly what
-- happens, and for the copying version it is a safe over-approximation.
--
-- **Globals / resources.**
--
-- ```
-- ExtGlobal <<compound_resource.baz>>.FieldAny -> [...]
-- ```
--
-- The call may store the listed memory into the resource. Once stored, that
-- memory is escaped and counts as aliased in every caller.
--
--
-- ## 4. How the caller uses it
--
-- At each call site, `instantiateSummary` maps every `ExtNode` to the caller's
-- own nodes:
--
-- * `ExtParam i` becomes whatever the actual argument `i` points to *in the
--   caller's graph*. This is where pre-existing aliasing comes back in.
-- * `ExtReturn i` becomes the caller's out-argument variable. A fresh cell is
--   created for it unless `FieldIdent` says the output is an existing node, in
--   which case the output is bound to that node.
-- * `ExtGlobal` and `ExtConst` become the corresponding global or constant node.
-- * `ExtPhantom base f` becomes the result of reading field `f` of the resolved
--   `base` in the caller's graph.
--
-- Every non-`FieldIdent` edge is then replayed as a field write on the resolved
-- nodes. Because it all goes through the caller's graph, the summary does not
-- need to be specialised to the context it is called from. One summary,
-- serialised into the object file, serves every call site and every module.
--
--
-- ## 5. Where the summary over-approximates
--
-- The summary is an *upper bound* on what the call may introduce. It may list
-- aliasing that never happens at runtime. That costs optimisation opportunities
-- but never correctness. The known sources are:
--
-- * **The phantom depth cap** (§2) merges everything below `base.f` into one
--   node. This produces some of the denser phantom-to-phantom lines in string
--   procedures such as `printTree1`.
-- * **Non-destructive updates are modelled as possibly in place** (§3).
-- * **Opaque calls** (higher-order `PrimHigher` and trait/virtual
--   `PrimVirtualCall`) are treated as "every pointer output may alias every
--   pointer input".
-- * **Generic (type-variable) values** are treated as possibly pointers, because
--   their runtime representation is boxed.
-- * **Values loaded from a global are identified with the global's own node.**
--   As a result, storing a loaded value back produces a self-edge such as
--   `ExtGlobal g.FieldAny -> [ExtGlobal g]`.
-- * **Allocation-site abstraction.** All cells allocated at one `lpvm alloc`
--   are a single node, so cells from different loop iterations or recursive
--   calls cannot be told apart.
--
-- None of these over-approximations change the meaning of the summary: it lists
-- aliasing the call may introduce, and it never reports aliasing that existed
-- before the call.
--  END MAJOR DOC

-- During analysis the working state is a "PointsToGraph" (see
-- "PointsToGraph.hs"), tracking which fields point to what and in which
-- direction.  At proc exit, "projectSummary" shrinks it to the nodes a caller
-- can see (params and escaping values), producing a serializable
-- "ProcPTGSummary" (defined in "AST.hs").  At a call site,
-- "instantiateSummary" expands that summary back into the caller's graph.
type AliasMapLocal = PointsToGraph


-- For each size, record all reusable cells, more on this can be found under
-- the "Dead Memory Cell Analysis" section below.
-- Each reusable cell is recorded as "((var, startOffset), requiredParams)".
-- "var" is the variable (copy from it's last access) that can be reused
-- and requiredParams is a list of parameters that need to be non-aliased
-- before reusing that cell (caused by "MaybeAliasByParam").
type DeadCells = Map Int [((PrimArg, PrimArg), [PrimVarName])]


-- Intermediate data structure used during the analysis
type AnalysisInfo =
    (AliasMapLocal, Set InterestingCallProperty, MultiSpeczDepInfo, DeadCells)


aliasSccBottomUp :: SCC ProcSpec -> Compiler ()
aliasSccBottomUp (AcyclicSCC single) = do
    _ <- aliasProcBottomUp single -- immediate fixpoint if no mutual dependency
    return ()
-- | Gather all flags (indicating if any proc alias information changed or not)
--     by comparing transitive closure of the (key, value) pairs of the map;
--     Only cyclic procs need to reach a fixed point; False means alias info not
--     changed, so that a fixed point is reached.
aliasSccBottomUp procs@(CyclicSCC multi) = do
    changed <- mapM aliasProcBottomUp multi

    logAlias $ replicate 50 '>'
    logAlias $ "Check aliasing for CyclicSCC procs: " ++ show procs
    logAlias $ "Changes: " ++ show changed
    logAlias $ "Proc level alias changed? " ++ show (or changed)
    logAlias $ replicate 50 '>'

    -- Aliasing is always changed after the first run, so cyclic procs are
    -- analysed at least twice.
    when (or changed) $ aliasSccBottomUp procs


currentAliasInfo :: SCC ProcSpec
        -> Compiler [(ProcPTGSummary, Set InterestingCallProperty)]
currentAliasInfo (AcyclicSCC single) = do
    def <- getProcDef single
    let ProcDefPrim{procImplnAnalysis = analysis} = procImpln def
    return [extractAliasInfoFromAnalysis analysis]
currentAliasInfo procs@(CyclicSCC multi) =
    foldM (\info pspec -> do
        def <- getProcDef pspec
        let ProcDefPrim{procImplnAnalysis = analysis} = procImpln def
        return $ info ++ [extractAliasInfoFromAnalysis analysis]
        ) [] multi


-- extract "ProcPTGSummary" and "Set InterestingCallProperty" from
-- the given "ProcAnalysis"
extractAliasInfoFromAnalysis :: ProcAnalysis
        -> (ProcPTGSummary, Set InterestingCallProperty)
extractAliasInfoFromAnalysis analysis =
    (procArgPTGSummary analysis, procInterestingCallProperties analysis)

-- This comparison is CRUCIAL. The underlying data struct should
-- handle equal CORRECTLY.
isAliasInfoChanged :: (ProcPTGSummary, Set InterestingCallProperty)
                    -> (ProcPTGSummary, Set InterestingCallProperty) -> Bool
isAliasInfoChanged = (/=)

aliasProcBottomUp :: ProcSpec -> Compiler Bool
aliasProcBottomUp pspec = do
    logAlias $ replicate 50 '-'
    logAlias $ "Alias analysis proc (Bottom-up): " ++ show pspec
    logAlias $ replicate 50 '-'

    oldDef <- getProcDef pspec
    let ProcDefPrim{procImplnAnalysis = oldAnalysis} = procImpln oldDef
    -- Update alias analysis info to this proc
    updateProcDefM aliasProcDef pspec
    -- Get the new analysis info from the updated proc
    newDef <- getProcDef pspec
    let ProcDefPrim{procImplnAnalysis = newAnalysis} = procImpln newDef
    -- And compare if the [AliasInfo] changed.
    let oldAliasInfo = extractAliasInfoFromAnalysis oldAnalysis
    let newAliasInfo = extractAliasInfoFromAnalysis newAnalysis
    logAlias "================================================="
    logAlias $ "old: " ++ show oldAliasInfo
    logAlias $ "new: " ++ show newAliasInfo
    return $ isAliasInfoChanged oldAliasInfo newAliasInfo
    -- XXX wrong way to do this. Need to change type signatures of a bunch of
    -- functions start from aliasProcDef which is called by updateProcDefM


-- Check if any argument become stale in this (not inlined) proc call
-- Return updated ProcDef and a flag (indicating if proc analysis info changed)
aliasProcDef :: ProcDef -> Compiler ProcDef
aliasProcDef def
    -- Analyse every proc, inline ones included.  Calls to an inline proc can
    -- survive expansion (a trait-method dispatcher; a recursive {inline} proc,
    -- whose self-call is not inlined while inlining its body), and a callee
    -- with no summary reads as "result aliases nothing" -- unsound.
    | ProcDefPrim _ caller body _ _ <- procImpln def = do
        let oldImpln@(ProcDefPrim _ _ _ oldAnalysis speczBodies) =
             procImpln def
        logAlias $ show caller

        realParams <- (primParamName <$>) <$> protoRealParams caller
        -- Seed the entry graph: every real parameter is a maybe-aliased external
        -- node (its external aliasing is unknown until multi-spec proves it).
        let initAliasMap = List.foldl (flip seedParam) emptyPTG realParams

        -- Actual analysis
        (aliasMap, interestingCallProperties, multiSpeczDepInfo, _) <-
                aliasedByBody caller body
                    (initAliasMap, Set.empty, Map.empty, Map.empty)

        -- Project the final points-to graph onto the serialized, portable
        -- summary carrying field edges / pass-through aliases / escape.
        let summary = projectSummary caller aliasMap
        logAlias $ "^^^  PTG summary: " ++ show summary
        -- Update proc analysis with the new summary.  An inline proc is never
        -- specialised (Transform rejects it), so it must not advertise
        -- interesting params or request specialised callees: only its summary
        -- is recorded.
        let inline = procInline def
        let newAnalysis =
                oldAnalysis {
                    procArgPTGSummary = summary,
                    procInterestingCallProperties =
                        if inline then Set.empty else interestingCallProperties,
                    procMultiSpeczDepInfo =
                        if inline then Map.empty
                        -- drop call sites recorded with no conditions
                        else Map.filter (not . Set.null . snd) multiSpeczDepInfo}
        return $
            def { procImpln = oldImpln { procImplnAnalysis = newAnalysis } }
aliasProcDef def = return def


-- Analysis a "ProcBody".
aliasedByBody :: PrimProto -> ProcBody -> AnalysisInfo -> Compiler AnalysisInfo
aliasedByBody caller body analysisInfo =
    aliasedByPrims caller body analysisInfo >>=
    aliasedByFork caller body


-- Check alias created by prims of caller proc
aliasedByPrims :: PrimProto -> ProcBody -> AnalysisInfo -> Compiler AnalysisInfo
aliasedByPrims caller body analysisInfo = do
    let prims = bodyPrims body
    -- Analyse simple prims:
    -- (only process alias pairs incurred by move, access, cast)
    logAlias "\nAnalyse prims (aliasedByPrims):    "
    foldM (aliasedByPrim caller) analysisInfo prims


-- Recursively analyse forked body's prims
-- PrimFork only appears at the end of a ProcBody
aliasedByFork :: PrimProto -> ProcBody -> AnalysisInfo -> Compiler AnalysisInfo
aliasedByFork caller body analysisInfo = do
    logAlias "\nAnalyse forks (aliasedByFork):"
    let fork = bodyFork body
    case fork of
        PrimFork var _ _ fBodies deflt -> do
            logAlias ">>> Forking:"
            let (ptg, icp, msdi, dc) = analysisInfo
            let branchInfo idx =
                    (refineForkBranch (bodyPrims body) var idx ptg, icp, msdi, dc)
            analysisInfos <-
                mapM (\(idx, body') -> aliasedByBody caller body' (branchInfo idx))
                    $ [ (Just i, b) | (i, b) <- fBodies ]
                      ++ [ (Nothing, d) | d <- maybeToList deflt ]
            return $ mergeAnalysisInfo analysisInfos
        MergedFork{} -> do
            logAlias ">>> Merged fork:"
            fork' <- unMergeFork fork
            aliasedByFork caller body{bodyFork=fork'} analysisInfo
        NoFork -> do
            logAlias ">>> No fork."
            -- drop "deadCells", we don't need it after fork
            return analysisInfo


-- | Path refinement on entry to fork branch @idx@ (Nothing = default branch).
-- If the fork variable was computed in the enclosing body as
-- @icmp_eq/icmp_ne(x, n)@ for a small integer literal @n@, then in the branch
-- where @x == n@ holds, @x@ is a constant constructor (a small integer, never
-- an address: nothing is allocated in the null page), so it points to nothing.
-- Without this, the base case of a list recursion -- `?out = in` taken only
-- when `in` is `empty` -- reads as "the result may be the input list".
--
-- Shared by the analysis and the transform so both see the same graph.
refineForkBranch :: [Placed Prim] -> PrimVarName -> Maybe Integer
        -> AliasMapLocal -> AliasMapLocal
refineForkBranch prims forkV (Just idx) ptg =
    case [ (op, x, n) | PrimForeign "llvm" op _ args <- List.map content prims
                      , op `elem` ["icmp_eq", "icmp_ne"]
                      , (x, n, ArgVar{argVarName=t}) <- operands args
                      , t == forkV ] of
        [(op, x, n)]
            | n >= 0 && n < 4096
            , (op == "icmp_eq" && idx == 1) || (op == "icmp_ne" && idx == 0)
            , Map.member x (ptgEnv ptg) ->
                setVarNodes x Set.empty ptg
        _ -> ptg
  where
    operands [ArgVar{argVarName=x}, ArgInt n _, out] = [(x, n, out)]
    operands [ArgInt n _, ArgVar{argVarName=x}, out] = [(x, n, out)]
    operands _                                       = []
refineForkBranch _ _ Nothing ptg = ptg


aliasedByPrim :: PrimProto -> AnalysisInfo -> Placed Prim
        -> Compiler AnalysisInfo
aliasedByPrim proto info prim = do
    let (aliasMap, interestingCallProperties, multiSpeczDepInfo, deadCells) =
            info
    aliasMap' <- updateAliasedByPrim aliasMap prim
    (interestingCallProperties', multiSpeczDepInfo')
        <- updateMultiSpeczInfoByPrim
            proto (aliasMap, interestingCallProperties, multiSpeczDepInfo) prim
    (interestingCallProperties'', deadCells')
        <- updateDeadCellsByPrim
            proto (aliasMap, interestingCallProperties', deadCells) prim
    return
        (aliasMap', interestingCallProperties'', multiSpeczDepInfo', deadCells')


-- merge a list of "AnalysisInfo" after fork.
mergeAnalysisInfo :: [AnalysisInfo] -> AnalysisInfo
mergeAnalysisInfo infos =
    let (aliasMapList, interestingCallPropertiesList,
            multiSpeczDepInfoList, deadCellsList) = List.unzip4 infos
        aliasMap = List.foldl joinPTG emptyPTG aliasMapList
        interestingCallProperties =
            List.foldl Set.union Set.empty interestingCallPropertiesList
        multiSpeczDepInfo = if List.null multiSpeczDepInfoList
                            then Map.empty
                            else mergeMultiSpeczDepInfo multiSpeczDepInfoList
        -- We don't need "deadCells" after fork for now.
        deadCells = Map.empty
    in (aliasMap, interestingCallProperties, multiSpeczDepInfo, deadCells)


-- |Log a message, if we are logging optimisation activity.
logAlias :: String -> Compiler ()
logAlias = logMsg Analysis

----------------------------------------------------------------
--                 Proc Level Aliasing Analysis
----------------------------------------------------------------
-- Compute aliasMap on parameters for each procedure


-- | The transfer function: fold the effect of one prim
-- onto the points-to graph, then drop dead (final) variables so they stop
-- acting as aliasing roots.  A non-pointer argument contributes no aliasing.
updateAliasedByPrim :: AliasMapLocal -> Placed Prim -> Compiler AliasMapLocal
updateAliasedByPrim ptg placed = do
    let prim = content placed
    logAlias $ "--- transfer prim: " ++ show prim
    ptg' <- transferPrim ptg prim
    return $ dropFinalArgs ptg' (fst (primArgs prim))


-- | Apply one prim's points-to effect (before dead-var cleanup).
transferPrim :: PointsToGraph -> Prim -> Compiler PointsToGraph
transferPrim ptg prim = case prim of
    PrimCall _ spec _ args _ -> transferCall ptg spec args
    PrimForeign "lpvm" "alloc" _ [_, ArgVar{argVarName=out}] ->
        -- A fresh, unescaped local cell.
        return $ snd $ freshLocalNode out ptg
    PrimForeign "lpvm" "access" _ [struct, offset, _, _, member] ->
        transferAccess ptg struct offset member
    PrimForeign "lpvm" "mutate" flags args ->
        transferMutate ptg flags args
    PrimForeign "lpvm" "cast" _ [inp, outp] ->
        transferCopy False ptg inp outp
    PrimForeign "llvm" "move" _ [inp, outp] ->
        transferCopy True ptg inp outp
    PrimForeign "lpvm" "load" _ [ArgGlobal glob _, ArgVar{argVarName=out}] ->
        -- Anything read from a global is treated as the (escaping) global node.
        return $ addVarNodes out (Set.singleton (Node (GlobalNode glob))) ptg
    PrimForeign "lpvm" "store" _ [val, ArgGlobal glob _] ->
        transferStore ptg val glob
    -- Interior-pointer / tag-masking ops: `add`/`sub` compute
    -- an interior pointer into a base object; `and`/`or`/`xor` mask/unmask a
    -- boxed-constructor tag.  All are value-preserving w.r.t. the base address,
    -- so the result points into whatever the pointer operand(s) point to.
    PrimForeign "llvm" op _ args
        | op `elem` ["add", "sub", "and", "or", "xor"] ->
            transferInterior ptg args
    -- Indirect and virtual calls are opaque: assume the callee may alias its
    -- outputs to its inputs rather than silently assuming no aliasing.
    PrimHigher{}      -> conservativeTransfer ptg prim
    PrimVirtualCall{} -> conservativeTransfer ptg prim
    _ -> return ptg


-- | Wybe call: instantiate the callee's stored 'ProcPTGSummary' onto the
-- caller's graph (see 'instantiateSummary').
transferCall :: PointsToGraph -> ProcSpec -> [PrimArg] -> Compiler PointsToGraph
transferCall ptg spec args = do
    calleeDef <- getProcDef spec
    let ProcDefPrim _ calleeProto _ analysis _ = procImpln calleeDef
    instantiateSummary calleeProto args (procArgPTGSummary analysis) ptg


-- | The variable name of an 'ArgVar', if the arg is one.
argVarNameMaybe :: PrimArg -> Maybe PrimVarName
argVarNameMaybe ArgVar{argVarName=v} = Just v
argVarNameMaybe _                    = Nothing


----------------------------------------------------------------
--        Rich interprocedural summary (ProcPTGSummary)
----------------------------------------------------------------
-- The summary is the projection of a proc's final PointsToGraph onto the nodes
-- visible across the call boundary.  It carries field edges (embedding) and
-- direct pass-through aliases.  Node identity is made portable (ParameterID-keyed
-- 'ExtNode') so the summary serializes into object files and instantiates at any
-- call site.


-- | Collapse a phantom-of-phantom back to a single phantom, capping phantom
-- nesting at depth 1.  Without this bound a self-recursive proc would wrap one
-- more phantom per SCC iteration and the fixpoint would never converge.
collapsePhantom :: ExtNode -> ExtNode
collapsePhantom (ExtPhantom inner@ExtPhantom{} _) = inner
collapsePhantom e                                 = e


-- | Convert the proc's local PointsToGraph into the serializable
-- 'ProcPTGSummary'.  The summary can only name things a caller can see, so this
-- rewrites every reachable node into a caller-visible 'ExtNode' identity while
-- keeping the field structure:
--
--   * Start from each param's node plus whatever its variable points to at exit.
--     A structure the proc builds and returns is a local node, but because it is
--     bound to an output param it folds into that param's 'ExtReturn'.
--   * Walk the field edges from those roots.  A local cell with no caller-visible
--     name becomes a fresh 'ExtPhantom' (depth-capped by 'collapsePhantom').
--   * An output bound directly to another param's memory (`?out = in`) is
--     identity, not a field -- recorded as a 'FieldIdent' edge from the output to
--     its source(s).
projectSummary :: PrimProto -> PointsToGraph -> ProcPTGSummary
projectSummary proto ptg =
    let indexed  = List.zip [0..] (primProtoParams proto)
        -- name -> the external identity of that param's own node
        paramExt = Map.fromList
            [ (primParamName p
              , if isInputFlow (primParamFlow p) then ExtParam i else ExtReturn i)
            | (i, p) <- indexed ]
        -- The external identity of a node origin, if it has a portable one.  A
        -- LocalNode has none (it is folded into a root's ext / a phantom).
        extOfOrigin :: NodeOrigin -> Maybe ExtNode
        extOfOrigin o = case o of
            ParamNode nm       -> Map.lookup nm paramExt
            ReturnNode nm      -> Map.lookup nm paramExt
            GlobalNode g       -> Just (ExtGlobal g)
            ConstNode s        -> Just (ExtConst s)
            PhantomNode base f ->
                collapsePhantom . (`ExtPhantom` f) <$> extOfOrigin base
            LocalNode _        -> Nothing
        -- Roots: (ext identity, node set) for every param.
        roots =
            [ (ext, Set.insert (Node (ParamNode nm)) (varNodes ptg nm))
            | (_, p) <- indexed
            , let nm = primParamName p
            , Just ext <- [Map.lookup nm paramExt] ]
        -- Globals holding edges are roots too: a store into a global (directly
        -- or via a callee) is an edge *out of* the global node, e.g. global ->
        -- param, which a walk from the params alone never reaches.  Dropping it
        -- would hide the escape from callers.
        globalRoots =
            [ (ExtGlobal g, Set.singleton n)
            | n@(Node (GlobalNode g)) <- Map.keys (ptgEdges ptg) ]
        -- Seed the node -> ext map: an external-origin node keeps its own
        -- identity; a local node folds into the root's ext (a returned/param
        -- structure).
        seedXlate = List.foldl'
            (\m (ext, ns) -> List.foldl'
                (\m' n -> case extOfOrigin (nodeOrigin n) of
                            Just self -> Map.insert n self m'
                            Nothing   -> Map.insertWith (\_ old -> old) n ext m')
                m (Set.toList ns))
            Map.empty (roots ++ globalRoots)
        -- Forward walk: assign identities and collect field edges.
        (xlate, edges) = bfs seedXlate Map.empty (Map.keys seedXlate)
        bfs xl acc []        = (xl, acc)
        bfs xl acc (n:queue) =
            let e       = xl Map.! n
                flds    = Map.findWithDefault Map.empty n (ptgEdges ptg)
                pairs   = [ (f, t) | (f, ts) <- Map.toList flds, t <- Set.toList ts ]
                (xl', acc', new) = List.foldl' (step n e) (xl, acc, []) pairs
            in bfs xl' acc' (new ++ queue)
        step n e (xl, acc, new) (f, t) =
            case extOfOrigin (nodeOrigin t) of
                Just x  ->
                    let (xl', new') = if Map.member t xl
                                        then (xl, new)
                                        else (Map.insert t x xl, t : new)
                        -- An edge n.f -> PhantomNode(n, f) only records that the
                        -- callee READ that field ('readFieldMat' materialising a
                        -- placeholder for its unknown contents).  It tells the
                        -- caller nothing its own graph doesn't, so it is walked
                        -- (to reach what lies beyond) but not emitted.  Emitted,
                        -- the phantom depth cap folds it into a self-loop which,
                        -- replayed onto a SET of caller nodes, writes an
                        -- all-to-all clique; along a chain of calls (string
                        -- interpolation) that compounds and compile time grows
                        -- far faster than the proc.
                        isReadPlaceholder =
                            nodeOrigin t == PhantomNode (nodeOrigin n) f
                        acc' = if isReadPlaceholder then acc
                                                    else addEdge acc e f x
                    in (xl', acc', new')
                Nothing -> case Map.lookup t xl of
                    Just x  -> (xl, addEdge acc e f x, new)
                    Nothing ->
                        let ph = collapsePhantom (ExtPhantom e f)
                        in (Map.insert t ph xl, addEdge acc e f ph, t : new)
        addEdge acc e f x =
            Map.insertWith (Map.unionWith Set.union) e
                (Map.singleton f (Set.singleton x)) acc
        -- `?out = in` makes out and in the *same* memory -- identity, which a field
        -- edge can't express.
        overlapAdj = Map.fromListWith Set.union $ concat
            [ [(extA, Set.singleton extB), (extB, Set.singleton extA)]
            | ((extA, nsA) : rest) <- List.tails roots
            , (extB, nsB) <- rest
            , extA /= extB
            , not (Set.null (Set.intersection nsA nsB)) ]
        componentOf start = go Set.empty (Set.singleton start)
          where
            go seen frontier
                | Set.null frontier = seen
                | otherwise =
                    let seen' = Set.union seen frontier
                        nbrs  = Set.unions
                                  [ Map.findWithDefault Set.empty e overlapAdj
                                  | e <- Set.toList frontier ]
                    in go seen' (Set.difference nbrs seen')
        identEdges =
            [ (ExtReturn i, srcs)
            | (i, p) <- indexed
            , not (isInputFlow (primParamFlow p))
            , let srcs = Set.delete (ExtReturn i) (componentOf (ExtReturn i))
            , not (Set.null srcs) ]
        -- Lift the pass-through identity into the edge graph
        edgesWithIdent = List.foldl'
            (\acc (rj, srcs) ->
                Set.foldr (\s a -> addEdge a rj FieldIdent s) acc srcs)
            edges identEdges
        -- An output whose value is an interior pointer of an input
        -- (`?out = in.field`) points to an external-origin node (a phantom or
        -- another param) that keeps its own identity rather than folding into the
        -- return.  The whole-node identity pass above (overlapAdj) only links
        -- outputs that *share* a node, so it misses this.  Record that the return
        -- IS that node, so a caller resolves the output to the memory it aliases.
        returnInteriorEdges =
            [ (ExtReturn i, e)
            | (i, p) <- indexed
            , not (isInputFlow (primParamFlow p))
            , n <- Set.toList (varNodes ptg (primParamName p))
            , Just e <- [extOfOrigin (nodeOrigin n)]
            , e /= ExtReturn i ]
        edgesFinal = List.foldl'
            (\acc (rj, e) -> addEdge acc rj FieldIdent e)
            edgesWithIdent returnInteriorEdges
    in ProcPTGSummary edgesFinal


-- | Paste a callee's 'ProcPTGSummary' into the caller's graph at a call site.
-- Resolve each callee 'ExtNode' to the caller nodes it stands for:
--
--   * input param  -> the actual argument's nodes (mint one if nodeless)
--   * output param -> the caller's out-argument (mint a cell if absent)
--   * global/const -> its sink
--   * phantom      -> its field read on its base in the caller
instantiateSummary :: PrimProto -> [PrimArg] -> ProcPTGSummary
        -> PointsToGraph -> Compiler PointsToGraph
instantiateSummary calleeProto args (ProcPTGSummary summary) ptg0 = do
    -- Collect every ext node that needs resolving: the edge keys and their targets.
    let extNodes = Set.toList $ Set.unions
            [ Map.keysSet summary
            , Set.unions [ Set.unions (Map.elems fm)
                         | fm <- Map.elems summary ] ]
    -- Resolve every ext node to caller nodes, threading the (possibly extended) graph.
    (sigma, ptg1) <- foldM
        (\(memo, g) e -> do
            (_, memo', g') <- resolveExt e (memo, g)
            return (memo', g'))
        (Map.empty, ptg0) extNodes
    let lookupSig e = Map.findWithDefault Set.empty e sigma
    -- Replay field edges: base.f -> tgt embeds the resolved tgt in the resolved
    -- base's f.  Skip 'FieldIdent' (already resolved).
    let ptg2 = List.foldl'
            (\g (base, fm) ->
                let bases = lookupSig base
                in List.foldl'
                    (\g' (f, tgts) ->
                        if f == FieldIdent then g' else
                        let tgtNs = Set.unions (List.map lookupSig (Set.toList tgts))
                        in Set.foldr (\n -> writeField n f tgtNs) g' bases)
                    g (Map.toList fm))
            ptg1 (Map.toList summary)
    -- Out-args were already bound while resolving, so return as-is.
    return ptg2
  where
    argAt i = if i >= 0 && i < List.length args then Just (args !! i) else Nothing
    isExtReturn ExtReturn{} = True
    isExtReturn _           = False
    notExtReturn = not . isExtReturn
    -- The nodes an ext node IS (shares memory with).  Empty if fresh/non-aliased.
    identSourcesOf e = Map.findWithDefault Set.empty FieldIdent
                           (Map.findWithDefault Map.empty e summary)

    -- Resolve one 'ExtNode' to the caller nodes it stands for (memoized).
    resolveExt :: ExtNode -> (Map ExtNode (Set Node), PointsToGraph)
            -> Compiler (Set Node, Map ExtNode (Set Node), PointsToGraph)
    resolveExt ext (memo, g) =
        case Map.lookup ext memo of
            Just ns -> return (ns, memo, g)
            Nothing -> do
                (ns, memo', g') <- compute ext memo g
                return (ns, Map.insert ext ns memo', g')

    compute ext memo g = case ext of
        ExtParam i  -> resolveArg (argAt i) memo g
        ExtReturn i ->
            -- A pass-through return shares its sources' nodes instead of minting
            case identSourcesOf (ExtReturn i) of
                srcs | Set.null srcs -> resolveOut (argAt i) memo g
                srcs -> do
                    -- Resolve the concrete (non-return) sources and union them.
                    -- Pure sibling-return merges fall to the min-return mint below.
                    let nonRet = [ s | s <- Set.toList srcs, notExtReturn s ]
                    (inNs, memoA, gA) <- foldM
                        (\(acc, m, gg) s -> do
                            (ns, m', gg') <- resolveExt s (m, gg)
                            return (Set.union acc ns, m', gg'))
                        (Set.empty, memo, g) nonRet
                    (ns, memoB, gB) <-
                        if not (Set.null inNs)
                            then return (inNs, memoA, gA)
                            else
                                -- Pure sibling merge: the lowest-indexed return
                                -- mints the shared cell; the rest resolve to it.
                                let comp   = Set.insert (ExtReturn i) srcs
                                    minRet = Set.findMin
                                                 (Set.filter isExtReturn comp)
                                in if minRet == ExtReturn i
                                    then resolveOut (argAt i) memoA gA
                                    else resolveExt minRet (memoA, gA)
                    let gC = case argAt i >>= argVarNameMaybe of
                                Just v  -> addVarNodes v ns gB
                                Nothing -> gB
                    return (ns, memoB, gC)
        ExtGlobal gl -> return (Set.singleton (Node (GlobalNode gl)), memo, g)
        ExtConst s   -> return (Set.singleton (Node (ConstNode s)), memo, g)
        ExtPhantom base f -> do
            (baseNs, memo', g') <- resolveExt base (memo, g)
            let (collected, g'') = Set.foldr
                    (\n (acc, gg) -> let (rs, gg') = readFieldMat n f gg
                                     in (Set.union acc rs, gg'))
                    (Set.empty, g') baseNs
            return (collected, memo', g'')

    -- An input param resolves to the actual arg's nodes.  A non-variable arg
    -- resolves to its sink ('rawSourceNodes': ConstNode / GlobalNode / a
    -- closure's captured args); dropping it would make a return that IS, or
    -- embeds, a constant read as fresh and get it updated in place inside
    -- static data.  A nodeless pointer var gets a fresh node so it still shares
    -- its summary class's identity.
    --
    -- If the arg variable already carries points-to nodes we use them regardless
    -- of its representation test: it is being tracked as a pointer (e.g. a value
    -- cast through a transparent single-field wrapper, whose type reads as a word
    -- even though it holds an address).  Only a nodeless var falls back to the
    -- representation check before minting a fresh node.
    resolveArg (Just arg) memo gg =
        case argVarNameMaybe arg of
            Just v | ns <- varNodes gg v, not (Set.null ns) ->
                return (ns, memo, gg)
            Just v -> do
                ptr <- argMayBePointer arg
                if ptr
                    then let (n, gg') = freshLocalNode v gg
                         in return (Set.singleton n, memo, gg')
                    else return (Set.empty, memo, gg)
            Nothing -> return (rawSourceNodes gg arg, memo, gg)
    resolveArg Nothing memo gg = return (Set.empty, memo, gg)
    -- A genuinely fresh return: whatever the out-arg points to, or a fresh cell.
    resolveOut (Just ArgVar{argVarName=v}) memo gg =
        let existing = varNodes gg v
        in if Set.null existing
            then let (n, gg') = freshLocalNode v gg
                 in return (Set.singleton n, memo, gg')
            else return (existing, memo, gg)
    resolveOut _ memo gg = return (Set.empty, memo, gg)


-- | Field read: point the member at whatever the struct's field holds.
-- Skipped when the member is not a pointer.  For each node the struct points to,
-- 'readFieldMat' reads field 'key': it materializes a phantom (external base) or
-- falls back to the base node (local base, unknown field), keeping an interior
-- read conservatively aliased.
transferAccess :: PointsToGraph -> PrimArg -> PrimArg -> PrimArg
        -> Compiler PointsToGraph
transferAccess ptg struct offset member = case member of
    ArgVar{argVarName=mv} -> do
        ptrMember <- argIsPointer member
        if not ptrMember
            then return ptg
            else do
                let key = keyOfOffset (fromIntegral <$> argIntVal offset)
                let structNodes = rawSourceNodes ptg struct
                let (collected, ptg') = Set.foldr
                        (\n (acc, g) -> let (ns, g') = readFieldMat n key g
                                        in (Set.union acc ns, g'))
                        (Set.empty, ptg) structNodes
                return $ addVarNodes mv collected ptg'
    _ -> return ptg


-- | Field write.  (1) Struct edge: point fOut at whatever fIn points to -- unless
-- `noalias` marks it a genuinely fresh copy, in which case fOut gets a fresh local
-- node.  (2) Field store: for every node fOut points to, store the member into its
-- field 'key' (skipped when member is not a pointer).
transferMutate :: PointsToGraph -> [Ident] -> [PrimArg] -> Compiler PointsToGraph
transferMutate ptg flags [fIn, fOut, offset, _, _, _, member] = do
    let noalias = "noalias" `elem` flags
    let key     = keyOfOffset (fromIntegral <$> argIntVal offset)
    let fInNodes = rawSourceNodes ptg fIn
    let (ptg1, storeInto) = case fOut of
            ArgVar{argVarName=fo}
                | noalias   -> let (n, g) = freshLocalNode fo ptg
                               in (g, Set.singleton n)
                | otherwise -> let g = addVarNodes fo fInNodes ptg
                               in (g, Set.union fInNodes (varNodes g fo))
            _ -> (ptg, fInNodes)
    ptrMember <- argIsPointer member
    let memberNodes = if ptrMember then rawSourceNodes ptg1 member else Set.empty
    return $ Set.foldr (\n g -> writeField n key memberNodes g) ptg1 storeInto
transferMutate ptg _ _ = return ptg


-- | Value-preserving copy: out points at whatever in points at.  When `gated` is
-- set (an `llvm move`), the copy only carries points-to info if the source is
-- pointer-represented: copying a non-pointer scalar (e.g. an int) must not alias
-- two values that merely share a numeric value.  When `gated` is unset (an
-- `lpvm cast`), the copy is ungated because a cast may move an address through an
-- int-typed intermediate and must still carry the points-to set.
--
-- A generically-typed (type-variable) source is also carried: its representation
-- is unknown here -- a generic proc is compiled once with a uniform boxed
-- representation, so the value may be a pointer at runtime ('typeNeedsBoxing').
-- Treating `?out = in` on a generic type as non-aliasing is unsound (an identity
-- function like `force_box(x:X):X = x` would wrongly report its result as
-- unaliased to its argument).  Call sites stay precise: 'instantiateSummary'
-- resolves the identity against the actual argument type, so a generic proc
-- applied to a non-pointer scalar still yields no alias.
transferCopy :: Bool -> PointsToGraph -> PrimArg -> PrimArg
        -> Compiler PointsToGraph
transferCopy gated ptg inp outp = do
    carry <- if gated then argMayBePointer inp else return True
    return $ case outp of
        ArgVar{argVarName=out} | carry ->
            addVarNodes out (rawSourceNodes ptg inp) ptg
        _ -> ptg


-- | Global store: store val into the global node (under 'FieldAny').  The edge
-- from the (external) global node is what makes the stored value read as aliased.
transferStore :: PointsToGraph -> PrimArg -> GlobalInfo -> Compiler PointsToGraph
transferStore ptg val glob = do
    ptrVal <- argIsPointer val
    let valNodes = if ptrVal then rawSourceNodes ptg val else Set.empty
    let gNode    = Node (GlobalNode glob)
    return $ writeField gNode FieldAny valNodes ptg


-- | Interior-pointer / tag ops: every output points into whatever the pointer
-- inputs point to.
transferInterior :: PointsToGraph -> [PrimArg] -> Compiler PointsToGraph
transferInterior ptg args = do
    let ins  = [ a | a <- args, argFlowDirection a /= FlowOut ]
    let outs = [ v | a@ArgVar{argVarName=v} <- args, argFlowDirection a == FlowOut ]
    inNodeSets <- mapM (\a -> do ptr <- argIsPointer a
                                 return $ if ptr then rawSourceNodes ptg a
                                                 else Set.empty) ins
    let inNodes = Set.unions inNodeSets
    return $ List.foldl' (\g v -> addVarNodes v inNodes g) ptg outs


-- | Conservative "worst case" transfer for opaque prims (indirect 'PrimHigher'
-- and virtual 'PrimVirtualCall' calls): assume every pointer-ish output may alias
-- every pointer-ish input.  Fail-safe -- an unmodelled effect degrades to "may
-- alias", never to "no alias".
conservativeTransfer :: PointsToGraph -> Prim -> Compiler PointsToGraph
conservativeTransfer ptg prim = conservativeArgs ptg (fst (primArgs prim))


-- | The conservative transfer over an explicit argument list.
conservativeArgs :: PointsToGraph -> [PrimArg] -> Compiler PointsToGraph
conservativeArgs ptg args = do
    ptrs <- filterM argMayBePointer args
    let ins     = [ a | a <- ptrs, argFlowDirection a /= FlowOut ]
        outVars = [ v | a@ArgVar{argVarName=v} <- ptrs
                      , argFlowDirection a == FlowOut ]
        inNodes = Set.unions (List.map (rawSourceNodes ptg) ins)
    return $ List.foldl' (\g v -> addVarNodes v inNodes g) ptg outVars


-- | Nodes contributed by a source argument (pointer variables, global sinks,
-- and constant memory blocks).  Constant refs introduce a 'ConstNode'.  A
-- closure literal holds its captured args, so it contributes their nodes.
rawSourceNodes :: PointsToGraph -> PrimArg -> Set Node
rawSourceNodes ptg arg = case arg of
    ArgVar{argVarName=v} -> varNodes ptg v
    ArgGlobal glob _     -> Set.singleton (Node (GlobalNode glob))
    ArgConstRef ref _    -> Set.singleton (Node (ConstNode ref))
    ArgClosure _ closed _ -> Set.unions (List.map (rawSourceNodes ptg) closed)
    _                    -> Set.empty


-- | Is this argument's type represented as an address (pointer-like)?
argIsPointer :: PrimArg -> Compiler Bool
argIsPointer arg = do
    rep <- lookupTypeRepresentation (argType arg)
    return $ maybe False aliasedRep rep
  where
    aliasedRep CPointer = True
    aliasedRep Pointer  = True
    aliasedRep Func{}   = True
    aliasedRep _        = False


-- | Conservative pointer test: a value may be an address if its representation
-- is pointer-like OR its type is generic (a type variable / 'AnyType'), whose
-- representation is unknown here and which is boxed at runtime
-- ('typeNeedsBoxing').  Used wherever treating a possibly-pointer value as a
-- non-pointer (and so dropping its aliasing) would be unsound.
argMayBePointer :: PrimArg -> Compiler Bool
argMayBePointer arg = do
    ptr <- argIsPointer arg
    return $ ptr || typeNeedsBoxing (argType arg)


-- | Drop dead (final) argument variables from the environment.  Their
-- nodes and edges are retained; only the var->node bindings go,
-- so a dead var stops being an aliasing root.
dropFinalArgs :: PointsToGraph -> [PrimArg] -> PointsToGraph
dropFinalArgs ptg args =
    dropVars (Set.fromList
        [ v | ArgVar{argVarName=v, argVarFinal=True} <- args ]) ptg


----------------------------------------------------------------
--                 Global Level Aliasing Analysis
----------------------------------------------------------------
-- The local one above considers all parameters as aliased, and this global
-- one is to extend that by generating specialized procedures where
-- some parameters aren't aliased.
-- The code here is to analysis each procedure and list parameters
-- that are interesting for further use (in "Transform.hs").
-- We consider a parameter is interesting when the alias
-- information of that parameter can help us generate a
-- better version of that procedure.
-- More detail about Multiple Specialization can be found in "Transform.hs"


-- we say a real param is interesting if it can be updated
-- destructively when it doesn't alias to anything from outside
updateMultiSpeczInfoByPrim :: PrimProto
        -> (AliasMapLocal, Set InterestingCallProperty, MultiSpeczDepInfo)
        -> Placed Prim
        -> Compiler (Set InterestingCallProperty, MultiSpeczDepInfo)
updateMultiSpeczInfoByPrim proto
        (aliasMap, interestingCallProperties, multiSpeczDepInfo) prim =
    case content prim of
        PrimCall callSiteID spec _ args  _ -> do
            calleeDef <- getProcDef spec
            let ProcDefPrim _ calleeProto _ analysis _ = procImpln calleeDef
            let interestingPrimCallInfo = List.zip args [0..]
                    |> List.filter (\(arg, paramID) ->
                        -- we only care parameters that are interesting,
                        -- args that aren't struct(address) are removed.
                        Set.member (InterestingUnaliased paramID)
                                (procInterestingCallProperties analysis)
                        -- if a argument is used more than once,
                        -- then it should be aliased
                        && isArgVarUsedOnceInArgs arg args calleeProto)
                    |> Maybe.mapMaybe (\(arg, paramID) ->
                        fmap (\requiredParams -> (arg, paramID, requiredParams))
                            (isArgUnaliased aliasMap arg))
            logAlias $ "interestingPrimCallInfo: "
                    ++ show interestingPrimCallInfo
            -- update interesting params
            let newInterestingParams =
                    List.concatMap (\(_, _, x) -> x) interestingPrimCallInfo
            unless (List.null newInterestingParams)
                        $ logAlias $ "Found interesting params: "
                        ++ show newInterestingParams
            let interestingCallProperties' =
                    addInterestingUnaliasedParams proto
                        interestingCallProperties newInterestingParams
            -- update dependencies
            let infoItems = List.map (\(_, calleeParamID, requiredParams) ->
                    let requiredParamIDs =
                            List.map (parameterVarNameToID proto) requiredParams
                    in
                    NonAliasedParamCond calleeParamID requiredParamIDs
                    ) interestingPrimCallInfo
            multiSpeczDepInfo' <- updateMultiSpeczDepInfo multiSpeczDepInfo
                    callSiteID spec infoItems
            return (interestingCallProperties', multiSpeczDepInfo')
        PrimForeign "lpvm" "mutate" flags args ->
            case args of
                [fIn, _, _, ArgInt des _, _, _, _] ->
                    -- Skip "mutate" that is set to be destructive by
                    -- previous optimizer
                    if des /= 1
                    then
                        -- mutate only happens on struct(address)
                        case isArgUnaliased aliasMap fIn of
                        Just requiredParams -> do
                            logAlias $ "Found interesting params: "
                                    ++ show requiredParams
                            let interestingCallProperties' =
                                    addInterestingUnaliasedParams proto
                                        interestingCallProperties requiredParams
                            return
                                (interestingCallProperties', multiSpeczDepInfo)
                        Nothing ->
                            return
                                (interestingCallProperties, multiSpeczDepInfo)
                    else return (interestingCallProperties, multiSpeczDepInfo)
                _ ->
                    shouldnt "unable to match args of lpvm mutate instruction"
        _ -> return (interestingCallProperties, multiSpeczDepInfo)


-- It returns "Just requiredParams" if the given "PrimArg" isn't aliased and
-- isn't used after this point.
-- "requiredParams" is a list of params that needs to be non-aliased to make
-- the given "PrimArg" actually interesting (Caused by "MaybeAliasByParam").
-- A special case is that it returns "Just []" for "ArgInt", because "ArgInt"
-- can be used for struct tags.
-- It returns "Nothing" in other cases.
isArgUnaliased :: AliasMapLocal -> PrimArg -> Maybe [PrimVarName]
isArgUnaliased aliasMap ArgVar{argVarName=varName, argVarFinal=final}
    | final     = queryUnaliased aliasMap varName
    | otherwise = Nothing
isArgUnaliased _ (ArgInt _ _) = Just []
isArgUnaliased _ _ = Nothing


-- | Check if the argument escapes the current procedure via alias analysis.
-- Returns True if it's aliased to something outside the local scope (a global
-- or a parameter).  This is one of two escape checks used at alloc sites; the
-- other is the mutation-chain reachability set in Transform.hs
-- (computeEscapedVars).  An alloc must be heap-allocated if either check fires.
isArgEscaped :: AliasMapLocal -> PrimArg -> Bool
isArgEscaped aliasMap ArgVar{argVarName=varName} = queryEscaped aliasMap varName
isArgEscaped _ _ = True  -- constants/globals are conservatively considered escaped


-- return True if the given arg is only used once in given list of arg.
-- Unneeded params are ignored.
-- no need to worry about output var since it's in SSA form.
isArgVarUsedOnceInArgs :: PrimArg -> [PrimArg] -> PrimProto -> Bool
isArgVarUsedOnceInArgs ArgVar{argVarName=varName} args calleeProto =
    List.zip args (primProtoParams calleeProto)
    |> List.filter (\case
            (ArgVar{argVarName=varName'}, param)
                -> varName == varName' && paramIsNeeded param
            _
                -> False)
    |> List.length |> (== 1)
isArgVarUsedOnceInArgs _ _ _ = True -- we don't care about constant value


-- adding interesting unaliased params
addInterestingUnaliasedParams :: PrimProto -> Set InterestingCallProperty
        -> [PrimVarName] -> Set InterestingCallProperty
addInterestingUnaliasedParams proto properties params =
    List.map (InterestingUnaliased . (parameterVarNameToID proto)) params
    |> (List.foldr Set.insert) properties


-- adding new specz version dependency
updateMultiSpeczDepInfo :: MultiSpeczDepInfo -> CallSiteID -> ProcSpec
        -> [CallSiteProperty] -> Compiler MultiSpeczDepInfo
-- The call site is recorded even with no items: 'mergeMultiSpeczDepInfo' must
-- know that a branch *contains* the call without licensing any specialization.
-- Empty entries are dropped once the whole proc is analysed.
updateMultiSpeczDepInfo multiSpeczDepInfo callSiteID pSpec items = do
        unless (List.null items) $
            logAlias $ "Update MultiSpeczDepInfo, CallSiteID: " ++ show callSiteID
                ++ " ProcSpec: " ++ show pSpec ++ " items:" ++ show items
        return $ Map.alter (\x ->
            fromMaybe (pSpec, Set.empty) x
            |> second (Set.union (Set.fromList items))
            |> Just) callSiteID multiSpeczDepInfo


-- | Merge the MultiSpeczDepInfo of fork branches.  Code following a fork may be
-- duplicated into every branch keeping its CallSiteID, yet one call site gets a
-- single specialised callee.  So a callee param condition survives only if
-- EVERY branch containing the call site has it, with the union of the caller
-- params each branch requires.  (A left-biased 'Map.unions' let one branch's
-- "unaliased here" license the call in a branch where the arg is aliased.)
mergeMultiSpeczDepInfo :: [MultiSpeczDepInfo] -> MultiSpeczDepInfo
mergeMultiSpeczDepInfo = List.foldr1 (Map.unionWith combine)
  where
    combine (spec, a) (_, b) =
        let condMap s = Map.fromListWith List.union
                [ (p, rs) | NonAliasedParamCond p rs <- Set.toList s ]
            both = Map.intersectionWith List.union (condMap a) (condMap b)
            others = Set.filter (\case NonAliasedParamCond{} -> False
                                       _                     -> True)
                                (Set.union a b)
        in (spec, Set.union others $ Set.fromList
                    [ NonAliasedParamCond p (List.sort (List.nub rs))
                    | (p, rs) <- Map.toList both ])


----------------------------------------------------------------
--                 Dead Memory Cell Analysis
----------------------------------------------------------------
-- This analyser finds dead memory cells so we can reuse them to
-- avoid some alloc instructions.
-- The currently alias map is undirectional, so we have to identify
-- dead cells using access instruction.
-- if there is an access instruction that reads some value from x,
-- then we consider x is dead if x is unaliased and final.
--
-- The transform part can be found in "Transform.hs".

-- XXX currently it relies on the size arg of the access instruction. Another
--       way (much more flexible) to do it is introducing some lpvm instructions
--       that do nothing and only provide information for the compiler.
-- TODO call "GC_free" on large unused dead cells.
--       (according to https://github.com/ivmai/bdwgc, > 8 bytes)
-- TODO we'd like this analysis to detect structures that are dead aside from
--       later access instructions, which could be moved earlier to allow the
--       structure to be reused.
-- TODO consider re-run the optimiser after this or even run this before the
--       optimiser.


-- Update dead cells info based on the given prim. If a dead cell comes from a
-- parameter, then we mark that parameter as interesting.
updateDeadCellsByPrim :: PrimProto
        -> (AliasMapLocal, Set InterestingCallProperty, DeadCells)
        -> Placed Prim -> Compiler (Set InterestingCallProperty, DeadCells)
updateDeadCellsByPrim proto (aliasMap, interestingCallProperties, deadCells)
        prim =
    case content prim of
        PrimForeign "lpvm" "access" _ args -> do
            deadCells'
                <- updateDeadCellsByAccessArgs (aliasMap, deadCells) args
            return (interestingCallProperties, deadCells')
        PrimForeign "lpvm" "alloc" _ args  -> do
            let (result, deadCells') = assignDeadCellsByAllocArgs deadCells args
            interestingCallProperties' <- case result of
                    Nothing -> return interestingCallProperties
                    Just (selectedCell, requiredParams) ->
                        if requiredParams /= []
                        then do
                            logAlias $ "Found interesting parameters in dead "
                                    ++ "cell analysis. " ++ show requiredParams
                            return $ addInterestingUnaliasedParams proto
                                        interestingCallProperties requiredParams
                        else return interestingCallProperties
            return (interestingCallProperties', deadCells')
        _ ->
            return (interestingCallProperties, deadCells)


-- Find new dead cell from the given "primArgs" of "access" instruction.
updateDeadCellsByAccessArgs :: (AliasMapLocal, DeadCells) -> [PrimArg]
        -> Compiler DeadCells
updateDeadCellsByAccessArgs (aliasMap, deadCells) primArgs = do
    case primArgs of
        -- [struct:type, offset:int, size:int, startOffset:int, ?member:type2]
        [struct@ArgVar{argVarName=varName}, _, ArgInt size _, startOffset, _] ->
            let size' = fromInteger size in
            case isArgUnaliased aliasMap struct of
                Just requiredParams -> do
                    logAlias $ "Found new dead cell: " ++ show varName
                            ++ " size:" ++ show size' ++ " requiredParams:"
                            ++ show requiredParams
                    let newCell = ((struct, startOffset), requiredParams)
                    return $ Map.alter (\x ->
                        (case x of
                            Nothing -> [newCell]
                            Just cells -> newCell:cells) |> Just)
                                    size' deadCells
                Nothing ->
                    return deadCells
        _ -> return deadCells


-- Try to assign a dead cell to reuse for the given "alloc" instruction.
-- It returns "(result, deadCells)". "result" is "Nothing" when there isn't a
-- suitable dead cell to reuse. Otherwise, result is
-- "Just ((selectedCell, startOffset), requiredParams)". "requiredParams"
-- contains parameters that need to be non-aliased before reusing the
-- "selectedCell" (Caused by "MaybeAliasByParam"). Note that this always tries
-- to assigned a cell with empty "requiredParams" first.
assignDeadCellsByAllocArgs :: DeadCells -> [PrimArg]
        -> (Maybe ((PrimArg, PrimArg), [PrimVarName]), DeadCells)
assignDeadCellsByAllocArgs deadCells primArgs =
    case primArgs of
        -- [size:int, ?struct:type]
        [ArgInt size _, struct] ->
            let size' = fromInteger size in
            case Map.lookup size' deadCells of
                Just cells ->
                    let assigned =
                            -- try to select one without "requiredParams".
                            case List.find (List.null . snd) cells of
                                Just x  -> Just x
                                Nothing -> case cells of
                                    []    -> Nothing
                                    (x:_) -> Just x
                    in
                    case assigned of
                        Nothing -> (Nothing, deadCells)
                        Just x  ->
                            -- XXX we need something better than this. In order to
                            -- have better optimization, we combine "requiredParams"
                            -- from all possible cells. However, it may create some
                            -- specialized versions that are identical.
                            let requiredParams =
                                    if List.null $ snd x
                                    then []
                                    else
                                        List.concatMap snd cells
                                        |> Set.fromList |> Set.toList
                            in
                            let cells' = List.delete x cells in
                            let deadCells' = Map.insert size' cells' deadCells in
                            (Just (fst x, requiredParams), deadCells')
                Nothing    -> (Nothing, deadCells)
        _ -> (Nothing, deadCells)

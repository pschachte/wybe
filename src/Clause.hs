--  File     : Clause.hs
--  Author   : Peter Schachte
--  Purpose  : Convert Wybe code to clausal (LPVM) form
--  Copyright: (c) 2014 Peter Schachte.  All rights reserved.
--  License  : Licensed under terms of the MIT license.  See the file
--           : LICENSE in the root directory of this project.


module Clause (compileProc, compileLocalVTables, fillGroundVTables,
               compileExternalVTables) where

import           AST
import           Control.Monad
import           Control.Monad.Trans               (lift, liftIO)
import           Control.Monad.Trans.Class
import           Control.Monad.Trans.State
import           Data.List                         as List
import           Data.Map                          as Map
import           Data.Maybe                        as Maybe
import           Data.Ord                          as Ord
import           Data.Set                          as Set
import           Data.Char                         (ord)
import           UnivSet                           as USet
import           Options                           (LogSelection (Clause))
import           Snippets
import           Text.ParserCombinators.Parsec.Pos
import           Util
import           Resources
import           UnivSet                           (emptyUnivSet)
import           Config                            (byteBits, wordSize, wordSizeBytes,
                                                    vtableNamePrefix, adapterNamePostfix,
                                                    specialName2)


----------------------------------------------------------------
--                 Clause compiler monad
----------------------------------------------------------------

-- |The clause compiler monad is a state transformer monad carrying the
--  clause compiler state over the compiler monad.
type ClauseComp = StateT ClauseCompState Compiler


-- |Associate a version number with each variable name.
type Numbering = Map VarName Int


-- |The state of compilation of a clause; used by the ClauseComp monad.
-- This allows us to assign a "version" number to each variable; each
-- time a variable is assigned, the number increments.  All input uses
-- (reads) of a variable in a given statement use the current number of
-- the variable, and output (write) uses use the next number.  This
-- ensures that even a input use that follows an output use in the same
-- statement gets the current number.  At the end of each statement, the
-- next variable map is copied to the current variable map, so input
-- uses of a variable in the following statement refer to the output
-- variables of the previous statement.
data ClauseCompState = ClauseCompState {
        currVars       :: Numbering,   -- ^current var number for each var
        nextVars       :: Numbering,   -- ^var numbers after current stmt
        nextCallSiteID :: CallSiteID,  -- ^The next callSiteID to use
        vTableParamDict :: Map TypeVarBound PrimParam,
                                       -- ^compiled vtable params
        closureTarget  :: Maybe (ProcSpec, [PrimParam]),
                                       -- ^for a closure, the proc it calls and
                                       -- the vtable params to pass to it
        clauseImpurity :: Impurity    -- ^Impurity of the enclosing proc
        }


initClauseComp :: Impurity -> ClauseCompState
initClauseComp = ClauseCompState Map.empty Map.empty 0 Map.empty Nothing


-- |Get the next versioned name of the specified variable
nextVar :: String -> ClauseComp PrimVarName
nextVar name = do
    newNum <- gets (maybe 0 (+1) . Map.lookup name . nextVars)
    modify $ \st -> st {nextVars = Map.insert name newNum $ nextVars st}
    return $ PrimVarName name newNum


-- |Get the current versioned name of the specified variable
currVar :: String -> OptPos -> ClauseComp PrimVarName
currVar name pos = do
    dict <- gets currVars
    case Map.lookup name dict of
        Nothing -> do
            logClause $ "Found uninitialised variable " ++ name
            lift $ message Error
                    ("Uninitialised variable '" ++ name ++ "'") pos
            return $ PrimVarName name (-1)
        Just n -> return $ PrimVarName name n


-- |Get the current numbering
getCurrNumbering :: ClauseComp Numbering
getCurrNumbering = gets nextVars


-- |Set both current and next numberings to the specified mapping.
putNumberings :: Numbering -> ClauseComp ()
putNumberings numbering =
    modify (\st -> st {currVars = numbering, nextVars = numbering})


-- |Prepare for the next statement, promoting the final variable
-- numbering of the previous statement to be the current variable
-- numbering for the next statement.
finishStmt :: ClauseComp ()
finishStmt = do
    getCurrNumbering >>= putNumberings
    gets currVars >>= logClause . (("Finish with numbering " ++) . show)

-- |Return a list of prims to complete a proc body.  For a SemiDet body
-- that hasn't already had #success assigned a value, this will assign it
-- True; otherwise it'll be empty.
closingStmts :: Determinism -> [Param] -> ClauseComp [Placed Prim]
closingStmts detism params = do
    dict <- gets currVars
    let outs = List.filter (flowsOut . paramFlow) params
    logClause $ "Closing body with output parameters: " ++ show outs
    let undefs = List.filter (not . (`Map.member` dict) . paramName) outs
    logClause $ "  uninitialised outputs: " ++ show undefs
    assigns <- mapM (\Param{paramName=nm,paramType=ty}
                    -> assign nm ty (ArgUndef ty))
                    undefs
    tested <- Map.member outputStatusName <$> getCurrNumbering
    end <- if detism == SemiDet && not tested
               then (:assigns) <$> assign outputStatusName boolType (ArgInt 1 boolType)
               else return assigns
    logClause $ "Adding ending instructions: " ++ showPlacedPrims 4 end
    return end

-- |Return a prim to assign the specified value to the specified variable of the
-- specified type, and record the assignment.
assign :: String -> TypeSpec -> PrimArg -> ClauseComp (Placed Prim)
assign name typ val = do
    primVar <- nextVar name
    return $ Unplaced $ primMove val
           $ ArgVar primVar typ FlowOut Ordinary False


-- |Run a clause compiler function from the Compiler monad to compile
--  a generated procedure.
evalClauseComp :: Impurity -> ClauseComp t -> Compiler t
evalClauseComp impurity clcomp =
    evalStateT clcomp $ initClauseComp impurity


-- |Compile a ProcDefSrc to a ProcDefPrim, ie, compile a proc
--  definition in source form to one in clausal form.
compileProc :: ProcDef -> Int -> Compiler ProcDef
compileProc proc@ProcDef{procImpln=ProcDefPrim{}} _ =
    -- Vtable generation may add already-compiled adapter procs before the
    -- normal clause pass reaches this module
    return proc
compileProc proc procID =
    evalClauseComp (procImpurity proc) $ do
        let body = case procImpln proc of
                ProcDefSrc body -> body
                ProcDefAbstract -> []
                impl -> shouldnt $ "compileProc ProcDefPrim " ++ show impl
        let proto = procProto proc
        let procName = procProtoName proto
        let params = content <$> procProtoParams proto
        let boundedTypeParams = procBoundedTypeParams proc
        let closureOf = case procVariant proc of
                ClosureProc target _ -> Just target
                _                    -> Nothing
        -- A closure's vtables are held in its environment
        let vTableParams = (if isJust closureOf
                then List.map (\p -> p {primParamFlowType=Free}) else id)
                $ vtableParamsFor 0 boundedTypeParams
        let vTableParamDict = Map.fromList (zip boundedTypeParams vTableParams)
        modify (\st -> st {nextCallSiteID=procCallSiteCount proc
                          ,vTableParamDict=vTableParamDict
                          ,closureTarget=flip (,) vTableParams <$> closureOf})
        logClause $ "--------------\nCompiling proc " ++ show proto
        mapM_ (nextVar . paramName) $ List.filter (flowsIn . paramFlow) params
        finishStmt
        mSpec <- lift getModuleSpec
        let pSpec = ProcSpec mSpec procName procID Set.empty
        startVars <- getCurrNumbering
        compiled <- case procAbstract proc of
            Just id -> compileAbstractBody pSpec id params Det
            Nothing -> compileBody body params Det
        logClause $ "Compiled to  :"  ++ showBlock 4 compiled
        endVars <- getCurrNumbering
        logClause $ "  startVars  : " ++ show startVars
        logClause $ "  endVars    : " ++ show endVars
        logClause $ "  params     : " ++ show params
        let (freeParams, realParams) = if isJust closureOf
                then List.span ((== Free) . paramFlowType) params
                else ([], params)
            compileParams start ps = concat $ zipWith
                (compileParam gFlows startVars endVars procName)
                (scanl (\i f -> i + if flowsIn f && flowsOut f then 2 else 1) start
                    $ paramFlow <$> ps)
                ps
            freeParams' = compileParams 0 freeParams
            params' = if isJust closureOf
                then freeParams' ++ vTableParams
                    ++ compileParams (length freeParams' + length vTableParams)
                        realParams
                else compileParams 0 realParams ++ vTableParams
            gFlows  = makeGlobalFlows (zip [0..] params') $ procProtoResources proto
        let proto' = PrimProto (procProtoName proto) params' gFlows
        logClause $ "  comparams  : " ++ show params'
        logClause $ "  globalFlows: " ++ show gFlows
        callSiteCount <- gets nextCallSiteID
        return $ proc { procImpln = ProcDefPrim pSpec proto' compiled emptyProcAnalysis Map.empty,
                        procCallSiteCount = callSiteCount}


-- |Compile a proc body to LPVM form. By the time we get here, the form of the
--  body is very limited: it is a list of ProcCalls and ForeignCalls, possibly
--  ending with a single Cond statement whose test is a single TestBool
--  statement and whose then and else branches are also bodies satisfying these
--  conditions. If the proc is SemiDet, then the body must ends with a TestBool
--  statement, or with a Cond statement whose then and else branches satisfy
--  this condition. Everything else has already been transformed away.
--  Furthermore, TestBool statements only appear as the condition of a Cond
--  statement or, in the case of a SemiDet proc, as the final statement of a
--  body. This code assumes that these invariants are observed, and does not
--  worry whether the proc is Det or SemiDet.
compileBody :: [Placed Stmt] -> [Param] -> Determinism -> ClauseComp ProcBody
compileBody [] params detism = do
    logClause $ "Compiling empty body"
    end <- closingStmts detism params
    logClause $ "Compiling empty body produced:" ++ showPlacedPrims 4 end
    return $ ProcBody end NoFork
compileBody stmts params detism = do
    logClause $ "Compiling body:" ++ showBody 4 stmts
    let final = last stmts
    case content final of
        Cond tst thn els _ _ _ ->
          case content tst of
              TestBool var -> do
                front <- concat <$> mapM compileSimpleStmt (init stmts)
                compileCond front (place final) var thn els params detism
              tstStmt ->
                shouldnt $ "CompileBody of Cond with non-simple test:\n"
                           ++ show tstStmt
        -- XXX There shouldn't be any semidet code here any more
        call@(ProcCall _ SemiDet _ _) ->
            shouldnt "compileBody of SemiDet call"
        _ -> do
          prims <- concat <$> mapM compileSimpleStmt stmts
          end <- closingStmts detism params
          return $ ProcBody (prims++end) NoFork


-- |Compile an abstract trait method as a virtual call through the vtable
--  supplied for the trait's bounded type parameter.  The method's ordinary
--  parameters are still compiled as call arguments, and the usual closing
--  statements preserve their declared flows.
compileAbstractBody :: ProcSpec -> Int -> [Param] -> Determinism -> ClauseComp ProcBody
compileAbstractBody pSpec index params detism = do
    thisMod <- lift getModuleSpec
    vTableParamDict <- gets vTableParamDict
    procDef <- lift $ getProcDef pSpec
    let (dispatchBound, forwardedBounds) = methodVTableLayout thisMod procDef
    let vTableParam = trustFromJust "compileAbstractBody" $ Map.lookup dispatchBound vTableParamDict
    let vTableArg = primParamToArg vTableParam
    let forwardedVTableArgs =
            [ primParamToArg $ trustFromJust "compileAbstractBody" $
                  Map.lookup boundedTypeParam vTableParamDict
            | boundedTypeParam <- forwardedBounds
            ]
    callSiteID <- gets nextCallSiteID
    impurity <- gets clauseImpurity
    -- Compile each source-level parameter into its primitive calling form;
    -- parameters with both input and output flows may produce two arguments.
    let args = List.map paramToVar params
    (argPrims, args') <- compileArgs args
    gFlows <- lift $ getProcGlobalFlows pSpec
    let prim = Unplaced $ PrimVirtualCall callSiteID vTableArg index impurity
                    (args' ++ [vTableArg] ++ forwardedVTableArgs) gFlows
    finishStmt
    end <- closingStmts detism params
    return $ ProcBody ((Unplaced <$> argPrims) ++ prim:end) NoFork


compileCond :: [Placed Prim] -> OptPos -> Exp -> [Placed Stmt]
    -> [Placed Stmt] -> [Param] -> Determinism -> ClauseComp ProcBody
compileCond front pos (Typed expr _typ _) thn els params detism =
    compileCond front pos expr thn els params detism
compileCond front pos expr thn els params detism = do
    name' <- case expr of
        Var var ParamIn _ -> Just <$> currVar var Nothing
        _                 -> return Nothing
    logClause $ "conditional on " ++ show expr ++ " new name = " ++ show name'
    beforeTest <- getCurrNumbering
    thn' <- compileBody thn params detism
    afterThen <- getCurrNumbering
    logClause $ "  vars after then: " ++ show afterThen
    putNumberings beforeTest
    els' <- compileBody els params detism
    afterElse <- getCurrNumbering
    logClause $ "  vars after else: " ++ show afterElse
    let final = Map.intersectionWith max afterThen afterElse
    putNumberings final
    logClause $ "  vars after ite: " ++ show final
    let thnAssigns = reconcilingAssignments afterThen final params
    let elsAssigns = reconcilingAssignments afterElse final params
    case expr of
        IntValue 0 ->
            return $ prependToBody front $ appendToBody els' elsAssigns
        IntValue _ ->
            return $ prependToBody front $ appendToBody thn' thnAssigns
        Var _ ParamIn _ ->
            return $ ProcBody front
                $ PrimFork (fromJust name') boolType False
                  (zip [0..] [appendToBody els' elsAssigns, appendToBody thn' thnAssigns])
                Nothing
        _ ->
            shouldnt $ "TestBool with invalid argument " ++ show expr

compileSimpleStmt :: Placed Stmt -> ClauseComp [Placed Prim]
compileSimpleStmt stmt = do
    logClause $ "Compiling " ++ showStmt 4 (content stmt)
    stmt' <- compileSimpleStmt' (content stmt)
    finishStmt
    logClause $ "Compiled to " ++ show stmt'
    return $ (`maybePlace` place stmt) <$> stmt'

compileSimpleStmt' :: Stmt -> ClauseComp [Prim]
compileSimpleStmt' call@(ProcCall func _ _ args) = do
    logClause $ "Compiling call " ++ showStmt 4 call
    callSiteID <- gets nextCallSiteID
    modify (\st -> st {nextCallSiteID = callSiteID + 1})
    impurity <- gets clauseImpurity
    case func of
        First mod name procID -> do
            let procID' = trustFromJust ("compileSimpleStmt' for " ++ showStmt 4 call)
                            procID
            let pSpec = ProcSpec mod name procID' generalVersion
            procDef <- lift (getProcDef pSpec)
            let impurity' = max impurity (procImpurity procDef)
            let params = procProtoParams $ procProto procDef
            let boundedTypeParams = procBoundedTypeParams procDef
            let typeVarMap = getTypeVarMap params args
            target <- gets closureTarget
            vTables <- case target of
                Just (spec, vtableParams) | spec == pSpec ->
                    return $ (,) [] . primParamToArg <$> vtableParams
                _ -> mapM (compileVTableArg typeVarMap) boundedTypeParams
            let (vTablePrims, vTableArgs) =
                    (concatMap fst vTables, snd <$> vTables)
            logClause $ "vTableArgs for " ++ name ++ ": " ++ show vTableArgs
            flows <- paramFlow <$$> lift (getParams pSpec)
            (argPrims, args') <- mconcat
                <$> zipWithM (placedApply . compileFlowArg) flows args
            gFlows <- lift $ getProcGlobalFlows pSpec
            return $ argPrims ++ vTablePrims
                ++ [PrimCall callSiteID pSpec impurity' (args' ++ vTableArgs) gFlows]
        Higher fn -> do
            let impurity' = max impurity . modifierImpurity . higherTypeModifiers 
                          . trustFromJust ("untyped higher-order term " ++ show fn) . maybeExpType $ content fn
            (fnPrims, fn') <- compileHigherFunc fn
            (argPrims, args') <- compileArgs args
            return $ fnPrims ++ argPrims
                ++ [PrimHigher callSiteID fn' impurity' args']
compileSimpleStmt' (ForeignCall "lpvm" "sizeof" flags [arg, out]) = do
    let ty = trustFromJust ("untyped in sizeof " ++ show arg)
           $ maybeExpType $ content arg
    unboxedSize <- case ty of
        Representation repn -> return $ typeRepSize repn
        TypeSpec modSpec name _ ->
            trustFromJust "compileSimpleStmt sizeof modTypeSize" 
                    <$> lift (getSpecModule "compileSimpleStmt sizeof" modTypeSize (modSpec ++ [name]))
        _ -> return wordSize
    let size = if "unboxed" `elem` flags then unboxedSize else min unboxedSize wordSize
    let sizeInUnit = if "bits" `elem` flags then size else size `ceilDiv` byteBits
    (outPrims, out') <- placedApply compileArg out
    return $ outPrims ++ [PrimForeign "lpvm" "cast" [] $
        ArgInt (fromIntegral sizeInUnit) intType : out']
compileSimpleStmt' (ForeignCall lang name flags args) = do
    (argPrims, args') <- compileArgs args
    return $ argPrims ++ [PrimForeign lang name flags args']
compileSimpleStmt' (TestBool expr) =
    -- Only for handling a TestBool other than as the condition of a Cond:
    compileSimpleStmt' $ content $ move (boolCast expr) (boolVarSet outputStatusName)
compileSimpleStmt' Nop =
    compileSimpleStmt' $ content $ move boolTrue (boolVarSet outputStatusName)
compileSimpleStmt' Fail =
    compileSimpleStmt' $ content $ move boolFalse (boolVarSet outputStatusName)
compileSimpleStmt' stmt =
    shouldnt $ "Normalisation left complex statement:\n" ++ showStmt 4 stmt


-- | Get a mapping from the type variable names to the argument types in a proc call
getTypeVarMap :: [Placed Param] -> [Placed Exp] -> Map TypeVarName TypeSpec
getTypeVarMap _ [] = Map.empty
getTypeVarMap params@(x:xs) args@(y:ys) =
    case (content x, content y) of
        (Param _ paramType _ _, Typed _ argType _) ->
            getTypeVarMap' paramType argType `Map.union` getTypeVarMap xs ys
        _ -> getTypeVarMap xs ys
getTypeVarMap params args = shouldnt $ "getTypeVariableMap " ++ show params ++ show args

getTypeVarMap' :: TypeSpec -> TypeSpec -> Map TypeVarName TypeSpec
getTypeVarMap' TypeVariable{typeVariableName=name} actual = Map.singleton name actual
getTypeVarMap' TypeSpec{typeParams=formals} TypeSpec{typeParams=actuals} =
    List.foldl' Map.union Map.empty $ zipWith getTypeVarMap' formals actuals
getTypeVarMap' HigherOrderType{higherTypeParams=formals}
           HigherOrderType{higherTypeParams=actuals} =
    List.foldl' Map.union Map.empty $ zipWith matchTypeFlows formals actuals
  where
    matchTypeFlows formal actual =
        getTypeVarMap' (typeFlowType formal) (typeFlowType actual)
getTypeVarMap' _ _ = Map.empty


-- |Compile the vtable for a bound on a type variable of a called proc, given the
-- types its type variables are bound to.  One that isn't in the call's params is
-- a type variable of the enclosing proc, used in the body of an anonymous proc.
compileVTableArg :: Map TypeVarName TypeSpec -> TypeVarBound
                 -> ClauseComp ([Prim], PrimArg)
compileVTableArg typeVarMap (paramVarName,paramVarBound) = do
    let argType = Map.findWithDefault (TypeVariable paramVarName Set.empty)
                    paramVarName typeVarMap
    compileRequirementVTable $ TraitImplSpec paramVarBound argType


-- |Compile the vtable for a trait requirement. A requirement on one of this
-- proc's type variables uses the vtable passed in for that bound, or one
-- projected from a vtable for a bound implying it; any other requirement is
-- resolved to a trait implementation.
compileRequirementVTable :: TraitImplSpec -> ClauseComp ([Prim], PrimArg)
compileRequirementVTable
        (TraitImplSpec bound TypeVariable{typeVariableName=name}) = do
    param <- localVTableParam name bound
    case param of
        Just param' -> return ([], primParamToArg param')
        Nothing -> do
            vTableParamDict <- gets vTableParamDict
            projections <- catMaybes <$> mapM
                (uncurry $ prerequisiteProjection name bound)
                (Map.toList vTableParamDict)
            case projections of
                [(param', offset)] -> projectVTable param' offset
                _ -> shouldnt $ "compileRequirementVTable for vtable: "
                    ++ show (name, bound)
compileRequirementVTable requested = compileImplVTableArg requested


-- |The vtable param of this proc for the specified bound on one of its type
-- variables.  A bound with the same trait but different trait arguments is
-- accepted if it is the only such param.
localVTableParam :: TypeVarName -> TraitSpec -> ClauseComp (Maybe PrimParam)
localVTableParam name bound = do
    vTableParamDict <- gets vTableParamDict
    let sameTraitParams =
            [ param
            | ((name', bound'), param) <- Map.toList vTableParamDict
            , name' == name
            , typeModule bound' == typeModule bound
            ]
    return $ case Map.lookup (name, bound) vTableParamDict of
        Just param -> Just param
        Nothing -> case sameTraitParams of
            [matching] -> Just matching
            _ -> Nothing


-- |Find a supplied vtable containing the required prerequisite for the same
-- type variable, and its offset in method slots.
prerequisiteProjection :: TypeVarName -> TraitSpec -> TypeVarBound -> PrimParam
                       -> ClauseComp (Maybe (PrimParam, Int))
prerequisiteProjection wantedName wantedTrait (name, suppliedTrait) param
    | name /= wantedName = return Nothing
    | otherwise = do
        prerequisites <- lift $ traitPrerequisiteLayout suppliedTrait
        case List.findIndex (sameTraitConstraint wantedTrait) prerequisites of
            Nothing -> return Nothing
            Just index -> do
                counts <- lift $ mapM (fmap length . abstractProcs)
                    (suppliedTrait : List.take index prerequisites)
                return $ Just (param, sum counts)


-- |Compile a pointer to a prerequisite vtable at the given method-slot offset.
projectVTable :: PrimParam -> Int -> ClauseComp ([Prim], PrimArg)
projectVTable param 0 = return ([], primParamToArg param)
projectVTable param offsetSlots = do
    castName <- nextVar $ vtableNamePrefix ++ "viewbase"
    name <- nextVar $ vtableNamePrefix ++ "view"
    let castOut = ArgVar castName (Representation Pointer) FlowOut Ordinary False
        castIn = castOut { argVarFlow = FlowIn }
        castPrim = PrimForeign "lpvm" "cast" [] [primParamToArg param, castOut]
        output = ArgVar name (Representation Pointer) FlowOut VTable False
        input = setArgType (Representation CPointer) $
            output { argVarFlow = FlowIn }
        offset = ArgInt (fromIntegral $ offsetSlots * wordSizeBytes) intType
        addPrim = PrimForeign "llvm" "add" [] [castIn, offset, output]
    return ([castPrim, addPrim], input)


-- |Build a pointer to a redundant implementation's data, embedded at a word
-- offset within a local host implementation's own standalone constant.
embedVTablePointer :: TraitImplSpec -> Int -> ClauseComp ([Prim], PrimArg)
embedVTablePointer host 0 =
    return ([], ArgGlobal (GlobalVTable host) (Representation CPointer))
embedVTablePointer host offsetSlots = do
    castName <- nextVar $ vtableNamePrefix ++ "viewbase"
    name <- nextVar $ vtableNamePrefix ++ "view"
    let base = ArgGlobal (GlobalVTable host) (Representation CPointer)
        castOut = ArgVar castName (Representation Pointer) FlowOut Ordinary False
        castIn = castOut { argVarFlow = FlowIn }
        castPrim = PrimForeign "lpvm" "cast" [] [base, castOut]
        output = ArgVar name (Representation Pointer) FlowOut VTable False
        input = setArgType (Representation CPointer) $
            output { argVarFlow = FlowIn }
        offset = ArgInt (fromIntegral $ offsetSlots * wordSizeBytes) intType
        addPrim = PrimForeign "llvm" "add" [] [castIn, offset, output]
    return ([castPrim, addPrim], input)


-- |Compile the vtable for a trait requirement by resolving it to a trait
-- implementation. Ordinary impls use their global table directly; partial
-- impls construct a complete table at run time from their global method
-- template and the vtables of their constraints.
compileImplVTableArg :: TraitImplSpec -> ClauseComp ([Prim], PrimArg)
compileImplVTableArg requested = do
    knownTraitImpls <- lift $ getModuleImplementationField modKnownTraitImpls
    let (declared, impl) = case resolveTraitImpl requested knownTraitImpls of
            TraitImplResolved spec value -> (spec, value)
            TraitImplNotFound -> shouldnt $
                "compileImplVTableArg: no implementation for "
                    ++ show requested
            TraitImplAmbiguous ambiguousReq candidates -> shouldnt $
                "compileImplVTableArg: ambiguous implementation for "
                    ++ show ambiguousReq ++ ": " ++ show candidates
    thisMod <- lift getModuleSpec
    let definingMod = fromMaybe thisMod $ traitImplMod impl
        concrete = trustFromJust
            ("specialising concrete vtable " ++ show declared ++ " for "
                ++ show (implType requested)) $
            specialiseTraitImpl declared $ implType requested
    (entry, methods, components, constraints) <- lift $
        vtableTemplateInfo declared definingMod
    let requiredConstraints = requestedConstraints constraints declared requested
        ground = Set.null $ typeVarSet (implType concrete)
            `Set.union` typeVarSet (implTrait concrete)
    if List.null requiredConstraints then case entry of
        VTableStandalone _ _ ->
            return ([], ArgGlobal (GlobalVTable declared)
                (Representation CPointer))
        VTableEmbedded{embeddedHost=host, embeddedOffset=offsetSlots} ->
            embedVTablePointer host offsetSlots
    else if ground then do
        _ <- lift $ ensureConcreteVTable concrete declared methods
            components constraints
        return ([], ArgGlobal (GlobalVTable concrete) (Representation CPointer))
    else do
        (prefixPrims, template) <- case entry of
            VTableStandalone _ _ -> return
                ([], ArgGlobal (GlobalVTable declared) (Representation CPointer))
            VTableEmbedded{embeddedHost=host, embeddedOffset=offsetSlots} ->
                embedVTablePointer host offsetSlots
        compiledConstraints <- forM requiredConstraints $
            maybe (return ([], ArgInt 0 $ Representation CPointer))
                compileRequirementVTable
        resultName <- nextVar $ vtableNamePrefix ++ "runtime"
        let resultOut = ArgVar resultName (Representation CPointer)
                FlowOut VTable False
            resultIn = resultOut { argVarFlow = FlowIn }
            prim = PrimForeign "lpvm" "make_vtable" [] $
                [template, ArgInt (fromIntegral $ length methods) intType]
                ++ (snd <$> compiledConstraints) ++ [resultOut]
        return (prefixPrims ++ concatMap fst compiledConstraints ++ [prim], resultIn)


-- |Specialise the constraint slots of a trait implementation declaration for a
-- requested implementation.
requestedConstraints :: [Maybe VTableConstraint] -> TraitImplSpec -> TraitImplSpec
                     -> [Maybe TraitImplSpec]
requestedConstraints constraints declared requested =
    (specialise <$>) <$> constraints
  where
    bindings = trustFromJust
        ("requesting " ++ show requested ++ " from " ++ show declared) $
        traitImplBindings declared requested
    specialise (ty, bound) = TraitImplSpec
        (substituteTypeVars bindings bound) (substituteTypeVars bindings ty)


-- |Return the method template, component layout and constraint slots for a
-- trait implementation declaration.  There are no constraint slots if the
-- declaration's own table can be used as it is.  Otherwise, an embedded
-- implementation's template runs to the end of its host's methods, since its
-- adapters expect the host's layout, and its constraint slots are the host's.
vtableTemplateInfo :: TraitImplSpec -> ModSpec
                   -> Compiler (VTableEntry, [ConstValue], [VTableComponent],
                                [Maybe VTableConstraint])
vtableTemplateInfo declared definingMod = do
    vtables <- getModule modVTables `inModule` definingMod
    let entryFor spec = trustFromJust
            ("vtableTemplateInfo vtable for " ++ show spec) $
            Map.lookup spec vtables
        entry = entryFor declared
        standaloneInfo spec = case entryFor spec of
            VTableStandalone _ structID -> do
                info <- trustFromJustM
                    ("vtableTemplateInfo metadata for " ++ show spec) $
                    lookupConstInfo structID
                case info of
                    VTableInfo{vtableData=values, vtableComponents=components,
                               vtableConstraints=constraints} ->
                        let methodCount = sum $ vtableComponentMethods <$> components
                        in return (List.take methodCount values, components, constraints)
                    _ -> shouldnt $ "non-vtable metadata for " ++ show spec
            VTableEmbedded{} -> shouldnt $
                "embedded vtable host is not standalone: " ++ show spec
    case entry of
        VTableStandalone{} -> do
            (methods, components, constraints) <- standaloneInfo declared
            return (entry, methods, components,
                    if all groundConstraint constraints then []
                    else Just <$> constraints)
        VTableEmbedded{embeddedHost=host, embeddedOffset=offset,
                       embeddedMethods=methodCount,
                       embeddedConstraints=constraints} -> do
            (methods, components, _) <- standaloneInfo host
            let template = List.drop offset methods
                selected =
                    [ component { vtableComponentOffset = offset' }
                    | component <- components
                    , let offset' = vtableComponentOffset component - offset
                    , offset' >= 0 && offset' < methodCount
                    ]
            return (entry,
                    if List.null constraints then List.take methodCount template
                    else template,
                    selected, constraints)


-- |Materialise and cache a complete, ground vtable in the module using it.
-- Its method slots come from the selected declaration's template and its
-- constraint slots are pointers to recursively materialised constant tables.
ensureConcreteVTable :: TraitImplSpec -> TraitImplSpec
                     -> [ConstValue] -> [VTableComponent] -> [Maybe VTableConstraint]
                     -> Compiler StructID
ensureConcreteVTable concrete declared methods components constraints = do
    existing <- getModule $ Map.lookup concrete . modVTables
    case existing of
        Just (VTableStandalone _ structID) -> return structID
        Just VTableEmbedded{} ->
            shouldnt $ "concrete vtable unexpectedly embedded: " ++ show concrete
        Nothing -> do
            slots <- mapM (maybe (return $ IntStructMember 0 wordSizeBytes)
                                 (PointerStructMember <$$> ensureGroundVTable))
                $ requestedConstraints constraints declared concrete
            thisMod <- getModuleSpec
            index <- freshLocalVTableIndex thisMod
            let specialiseComponent component = component {
                    vtableComponentSpec = fromMaybe
                        (vtableComponentSpec component) $
                        specialiseTraitImpl (vtableComponentSpec component)
                            (implType concrete) }
                values = methods ++ slots
                info = VTableInfo
                    (wordSizeBytes * length values) values False index concrete
                    thisMod (specialiseComponent <$> components) []
            structID <- recordConstStruct info Nothing
            updateModule $ \mod -> mod { modVTables = Map.insert concrete
                (VTableStandalone index structID) $ modVTables mod }
            return structID


-- |Ensure the vtable for a ground requirement has an addressable entry in the
-- current module.  Resolving the requirement here also handles ordinary and
-- imported implementations.
ensureGroundVTable :: TraitImplSpec -> Compiler StructID
ensureGroundVTable requirement = do
    known <- getModuleImplementationField modKnownTraitImpls
    let (constraintDecl, constraintImpl) = case resolveTraitImpl requirement known of
            TraitImplResolved spec owner -> (spec, owner)
            TraitImplNotFound -> shouldnt $
                "ensureGroundVTable: no implementation for "
                    ++ show requirement
            TraitImplAmbiguous req candidates -> shouldnt $
                "ensureGroundVTable: ambiguous implementation for "
                    ++ show req ++ ": " ++ show candidates
    current <- getModuleSpec
    let ownerMod = fromMaybe current $ traitImplMod constraintImpl
        specialised = trustFromJust
            ("specialising constraint vtable " ++ show constraintDecl) $
            specialiseTraitImpl constraintDecl $ implType requirement
    unless (Set.null $ typeVarSet (implType specialised)
            `Set.union` typeVarSet (implTrait specialised)) $
        shouldnt $ "non-ground constraint of concrete vtable: "
            ++ show specialised
    (constraintEntry, constraintMethods, constraintComponents,
        constraintBounds) <- vtableTemplateInfo constraintDecl ownerMod
    if List.null constraintBounds
        then ensureStandaloneVTable constraintDecl ownerMod constraintEntry
                constraintMethods constraintComponents
        else ensureConcreteVTable specialised constraintDecl
                constraintMethods constraintComponents constraintBounds


-- |Ensure an unconstrained dependency has an addressable standalone entry in
-- the current module. Local standalone tables are reused, imported tables get
-- an external declaration, and embedded tables are copied into a small local
-- standalone constant when their address is needed in a constant initializer.
ensureStandaloneVTable :: TraitImplSpec -> ModSpec -> VTableEntry
                       -> [ConstValue] -> [VTableComponent] -> Compiler StructID
ensureStandaloneVTable declared definingMod entry methods components = do
    thisMod <- getModuleSpec
    current <- getModule $ Map.lookup declared . modVTables
    case current of
        Just (VTableStandalone _ structID) -> return structID
        _ | definingMod == thisMod -> case entry of
                VTableStandalone _ structID -> return structID
                VTableEmbedded{} -> makeLocalCopy thisMod
          | otherwise -> case entry of
                VTableStandalone index sourceID -> do
                    source <- trustFromJustM
                        ("external vtable metadata for " ++ show declared) $
                        lookupConstInfo sourceID
                    external <- case source of
                        table@VTableInfo{} -> return table { vtableExternal = True }
                        _ -> shouldnt $ "external dependency is not a vtable: "
                            ++ show declared
                    structID <- recordConstStruct external Nothing
                    updateModule $ \mod -> mod { modVTables = Map.insert declared
                        (VTableStandalone index structID) $ modVTables mod }
                    return structID
                VTableEmbedded{} -> makeLocalCopy thisMod
  where
    makeLocalCopy thisMod = do
        index <- freshLocalVTableIndex thisMod
        let info = VTableInfo (wordSizeBytes * length methods) methods False
                index declared thisMod components []
        structID <- recordConstStruct info Nothing
        updateModule $ \mod -> mod { modVTables = Map.insert declared
            (VTableStandalone index structID) $ modVTables mod }
        return structID


freshLocalVTableIndex :: ModSpec -> Compiler Int
freshLocalVTableIndex thisMod = do
    entries <- getModule $ Map.elems . modVTables
    indices <- catMaybes <$> forM entries vtableIndexFor
    return $ case indices of
        [] -> 0
        _ -> maximum indices + 1
  where
    vtableIndexFor VTableEmbedded{} = return Nothing
    vtableIndexFor (VTableStandalone _ structID) = do
        id <- lookupConstInfo structID
        case id of
            Just VTableInfo{vtableMod=owner, vtableIndex=index}
                | owner == thisMod -> return $ Just index
            _ -> return Nothing


compileFlowArg :: FlowDirection -> Exp -> OptPos -> ClauseComp ([Prim], [PrimArg])
compileFlowArg flow (Typed exp typ coerce) pos = do
    logClause $ "Compiling expression " ++ show exp
    (prims, args) <- compileArg' typ exp pos
    args' <-
        if flowsOut flow && not (flowsOut $ flattenedExpFlow exp)
        then do
            out <- nextVar "_"
            return $ args ++ [ArgVar out typ FlowOut Ordinary False]
        else return args
    logClause $ "Expression compiled to " ++ show args'
    return (prims, args')
compileFlowArg _ exp pos = shouldnt $ "Compiling untyped argument " ++ show exp


-- |Compile a list of arguments, returning all the prims they need, and all the
-- arguments to pass.
compileArgs :: [Placed Exp] -> ClauseComp ([Prim], [PrimArg])
compileArgs args = mconcat <$> mapM (placedApply compileArg) args


compileArg :: Exp -> OptPos -> ClauseComp ([Prim], [PrimArg])
compileArg exp = compileFlowArg (flattenedExpFlow exp) exp

compileArg' :: TypeSpec -> Exp -> OptPos -> ClauseComp ([Prim], [PrimArg])
compileArg' typ (IntValue int) _ = return ([], [ArgInt int typ])
compileArg' typ (FloatValue float) _ = return ([], [ArgFloat float typ])
compileArg' typ (ConstStruct structID) _ = do
    return ([], [ArgConstRef structID typ])
compileArg' typ (CharValue char) _ = return ([], [ArgInt (fromIntegral $ ord char) typ])
compileArg' typ (Global info) _ = return ([], [ArgGlobal info typ])
compileArg' typ (Closure ms es) _ = do
    (argPrims, as) <- compileArgs es
    unless (sameLength es as)
           $ shouldnt "compileArg' Closure with in/out args"
    (vTablePrims, vTables) <- compileClosureVTables ms (content <$> es) typ
    return (argPrims ++ vTablePrims, [ArgClosure ms (as ++ vTables) typ])
compileArg' typ FailExpr _ = return ([], [ArgInt 0 typ])
compileArg' typ var@(Var name flow flowType) pos = do
    inArg <- if flowsIn flow
        then do
            currName <- currVar name pos
            return [ArgVar currName typ FlowIn flowType False]
        else return []
    outArg <- if flowsOut flow
        then do
            nextName <- nextVar name
            return [ArgVar nextName typ FlowOut flowType False]
        else return []
    return ([], inArg ++ outArg)
compileArg' ty exp@Typed{} pos =
    shouldnt $ "Compiling multi-typed expression "
                ++ show exp ++ " with type " ++ show ty
compileArg' typ arg _ =
    shouldnt $ "Normalisation left complex argument: " ++ show arg

-- |Compile the vtables a closure holds, given its free variables and its type.
-- The closure's own params don't have their declared types, so work out what its
-- type variables are bound to from the params of the proc it calls.  Also returns
-- the prims needed to construct the vtables.
compileClosureVTables :: ProcSpec -> [Exp] -> TypeSpec
                      -> ClauseComp ([Prim], [PrimArg])
compileClosureVTables pspec free typ = do
    def <- lift $ getProcDef pspec
    case (procVariant def, procBoundedTypeParams def) of
        (ClosureProc target _, bounds@(_:_)) -> do
            params <- lift $ procProtoParams . procProto <$> getProcDef target
            let actuals = (fromMaybe AnyType . maybeExpType <$> free)
                    ++ case typ of
                        HigherOrderType{higherTypeParams=flows} ->
                            typeFlowType <$> flows
                        _ -> []
                typeVarMap = List.foldl' Map.union Map.empty
                    $ zipWith getTypeVarMap' (paramType . content <$> params) actuals
            (prims, args) <- unzip <$> mapM (compileVTableArg typeVarMap) bounds
            return (concat prims, args)
        _ -> return ([], [])


compileHigherFunc :: Placed Exp -> ClauseComp ([Prim], PrimArg)
compileHigherFunc exp = do
    (prims, exps') <- placedApply compileArg exp
    case exps' of
        [arg] -> return (prims, arg)
        _ -> shouldnt $ "compileHigherFunc of " ++ show exp


reconcilingAssignments :: Numbering -> Numbering
                       -> [Param] -> [Placed Prim]
reconcilingAssignments caseVars jointVars params =
    Maybe.mapMaybe (reconcileOne caseVars jointVars) params


reconcileOne :: Numbering -> Numbering -> Param
             -> Maybe (Placed Prim)
reconcileOne caseVars jointVars (Param name ty flow ftype) =
    case (Map.lookup name caseVars,
          Map.lookup name jointVars)
    of (Just caseNum, Just jointNum) ->
         if caseNum /= jointNum && elem flow [ParamOut, ParamInOut]
         then Just $ Unplaced $
              PrimForeign "llvm" "move" []
              [ArgVar (PrimVarName name caseNum) ty FlowIn
                      ftype False,
               ArgVar (PrimVarName name jointNum) ty FlowOut
                      ftype False]
         else Nothing
       _ -> Nothing


compileParam :: GlobalFlows -> Numbering -> Numbering -> ProcName -> Int -> Param -> [PrimParam]
compileParam allFlows startVars endVars procName idx param@(Param name ty flow ftype) =
    [PrimParam (PrimVarName name num) ty FlowIn ftype (ParamInfo False gFlows)
    | flowsIn flow
    , let num = Map.findWithDefault
                (shouldnt ("compileParam for input param " ++ show param
                            ++ " of proc " ++ show procName))
                name startVars
          gFlows
            | (isResourcefulHigherOrder ||| genericType ||| (==AnyType)) ty
            = emptyGlobalFlows{globalFlowsParams=USet.singleton inIdx}
            | otherwise = emptyGlobalFlows
    ]
    ++
    [PrimParam (PrimVarName name num) ty FlowOut ftype (ParamInfo False gFlows)
    | flowsOut flow
    , let num = Map.findWithDefault
                (shouldnt ("compileParam for output param " ++ show param
                            ++ " of proc " ++ show procName))
                name endVars
          gFlows
            | isResourcefulHigherOrder ty = univGlobalFlows
            | genericType ty || ty == AnyType = emptyGlobalFlows{globalFlowsParams=UniversalSet}
            | otherwise = emptyGlobalFlows
    ]
  where
    inIdx = idx
    outIdx = if flowsIn flow then idx + 1 else idx


vtableParam :: Int -> PrimParam
vtableParam index =
    PrimParam (PrimVarName vtableNamePrefix index) (Representation CPointer)
            FlowIn VTable (ParamInfo False emptyGlobalFlows)


vtableParamsFor :: Int -> [TypeVarBound] -> [PrimParam]
vtableParamsFor idx bounds =
    [vtableParam i | (i, _) <- zip [idx..] bounds]


-- |The implementation of one of the traits whose methods a vtable holds.
data ImplComponent = ImplComponent {
        componentRequest :: TraitImplSpec,  -- ^The implementation required
        componentImpl :: TraitImplSpec,     -- ^The declaration resolving it
        componentProcs :: [ProcSpec],       -- ^The procs implementing its methods
        componentConstraints :: [(VTableConstraint, VTableConstraint)]
            -- ^The declaration's constraints, each in terms of the declaration's
            -- own type variables and then of the vtable's implementation
    }


-- |Resolve the trait of a local implementation and all its prerequisites, in
-- the order their methods appear in its vtable.
implComponents :: TraitImplSpec -> Compiler [ImplComponent]
implComponents ispec = do
    thisMod <- getModuleSpec
    knownTraitImpls <- getModuleImplementationField modKnownTraitImpls
    prerequisites <- traitPrerequisiteLayout $ implTrait ispec
    forM (implTrait ispec : prerequisites) $ \trait -> do
        let request = TraitImplSpec trait $ implType ispec
            (declared, impl) = case resolveTraitImpl request knownTraitImpls of
                TraitImplResolved spec value -> (spec, value)
                TraitImplNotFound -> shouldnt $
                    "missing trait prerequisite implementation " ++ show request
                TraitImplAmbiguous req candidates -> shouldnt $
                    "ambiguous trait prerequisite implementation " ++ show req
                        ++ ": " ++ show candidates
            bindings = fromMaybe Map.empty $ traitImplBindings declared request
            inHost = clearTypeVarBounds . substituteTypeVars bindings
            constraints =
                [ ((ty, clearTypeVarBounds bound), (inHost ty, inHost bound))
                | (name, bound) <- traitImplTypeBounds declared
                , let ty = TypeVariable name Set.empty
                ]
        procMap <- getModuleImplementationField modTraitImplProcs
            `inModule` fromMaybe thisMod (traitImplMod impl)
        let procs = trustFromJust
                ("trait implementation procedures for " ++ show declared) $
                Map.lookup declared procMap
        return $ ImplComponent request declared procs constraints


-- |The constraint slots of a vtable with the specified components.  Every
-- component's adapters use the same slots after the last method slot, so each
-- distinct constraint is stored once.
constraintSlots :: [ImplComponent] -> [VTableConstraint]
constraintSlots = List.nub . concatMap (List.map snd . componentConstraints)


-- |Whether a constraint is the same for every use of the implementation it
-- belongs to, so that its slot can be filled in the implementation's own table.
groundConstraint :: VTableConstraint -> Bool
groundConstraint (ty, bound) =
    Set.null $ typeVarSet ty `Set.union` typeVarSet bound


-- |Find the local trait impls that can share part of another one's vtable,
-- giving the entry for each.  A host must have the same implementing type,
-- though the bounds may differ, and must resolve the embedded trait and all its
-- prerequisites to the same implementations.
classifyLocalImpls :: [TraitImplSpec] -> Compiler (Map TraitImplSpec VTableEntry)
classifyLocalImpls localImpls = do
    components <- Map.fromList <$> mapM
        (\ispec -> (,) ispec <$> implComponents ispec) localImpls
    let embeddings x =
            [ (host, entry)
            | host <- localImpls
            , host /= x
            , entry <- maybeToList $
                embedImpl x (components Map.! x) host (components Map.! host) ]
        redundant = Set.fromList [x | x <- localImpls, not $ List.null $ embeddings x]
    return $ Map.fromList
        [ (x, entry)
        | x <- localImpls
        , (_, entry):_ <- [List.sortOn fst
            [e | e@(host, _) <- embeddings x, host `Set.notMember` redundant]]
        ]


-- |The entry embedding the first implementation in the vtable of the second, if
-- that is possible.
embedImpl :: TraitImplSpec -> [ImplComponent] -> TraitImplSpec -> [ImplComponent]
          -> Maybe VTableEntry
embedImpl ispec components host hostComponents = do
    guard $ implType ispec `sameTraitConstraint` implType host
    -- A table whose constraints are all ground has its own slots filled in, so
    -- can only be embedded if it has none.
    guard $ List.null needed || not (all groundConstraint needed)
    before <- List.find
        (\n -> (componentImpl <$> List.take (length components)
                    (List.drop n hostComponents))
                == (componentImpl <$> components))
        [1 .. length hostComponents - length components]
    bindings <- bindTypeVars Map.empty (implType host)
        (clearTypeVarBounds $ implType ispec)
    let inImpl (ty, bound) =
            (substituteTypeVars bindings ty, substituteTypeVars bindings bound)
        slots = [ if slot `elem` needed then Just slot else Nothing
                | slot <- inImpl <$> constraintSlots hostComponents ]
    guard $ all ((`elem` slots) . Just) needed
    return $ VTableEmbedded host (methodCount $ List.take before hostComponents)
        (methodCount components) (List.dropWhileEnd isNothing slots)
  where
    needed = constraintSlots components
    methodCount = sum . List.map (length . componentProcs)


-- |Compile all locally-defined trait vtables.  This must happen before clause
-- compilation because adapting a concrete implementation to the trait ABI can
-- add adapter procedures to the current module.
compileLocalVTables :: ModSpec -> Compiler ()
compileLocalVTables thisMod = do
    reenterModule thisMod
    traitImpls <- Map.map traitImplMod <$> getModuleImplementationField modKnownTraitImpls
    let localImpls = List.map fst $ Map.toAscList $ Map.filter isNothing traitImpls
    redundancy <- classifyLocalImpls localImpls
    vTables <- Map.fromAscList <$> mapM
        (\(index, ispec) -> do
            entry <- case Map.lookup ispec redundancy of
                Just embedded -> return embedded
                Nothing -> uncurry VTableStandalone <$> compileVTable index ispec
            return (ispec, entry))
        (zip [0..] localImpls)
    updateModule (\mod -> mod{ modVTables = Map.union vTables $ modVTables mod })
    reexitModule


-- |Fill in the constraint slots of the current module's vtables whose
-- constraints are all ground, so that they can be used directly.  The vtables of
-- every module in the SCC must have been compiled.
fillGroundVTables :: ModSpec -> Compiler ()
fillGroundVTables thisMod = do
    reenterModule thisMod
    entries <- getModule $ Map.elems . modVTables
    forM_ [structID | VTableStandalone _ structID <- entries] $ \structID -> do
        info <- lookupConstInfo structID
        case info of
            Just table@VTableInfo{vtableMod=owner, vtableData=methods,
                                  vtableConstraints=constraints@(_:_)}
                | owner == thisMod && all groundConstraint constraints -> do
                    slots <- forM constraints $ \(ty, bound) ->
                        PointerStructMember <$>
                            ensureGroundVTable (TraitImplSpec bound ty)
                    let values = methods ++ slots
                    replaceConstStruct structID table {
                        vtableSize = wordSizeBytes * length values,
                        vtableData = values }
            _ -> return ()
    reexitModule


-- |Compile declarations for the external vtables actually referenced by the
-- module's lowered code.
compileExternalVTables :: ModSpec -> Compiler ()
compileExternalVTables thisMod = do
    reenterModule thisMod
    defs <- concat . Map.elems <$> getModuleImplementationField modProcs
    let bodies = concatMap allProcBodies defs
        referenced = execState
            (mapM_ (mapLPVMBodyM (const $ return ()) collectVTable) bodies)
            Set.empty
        collectVTable (ArgGlobal (GlobalVTable ispec) _) = modify $ Set.insert ispec
        collectVTable _ = return ()
    currentVTables <- getModule modVTables
    traitImpls <- Map.map traitImplMod <$> getModuleImplementationField modKnownTraitImpls
    let addReferenced impls ispec
            | Map.member ispec currentVTables = impls
            | otherwise = case Map.lookup ispec traitImpls of
                Nothing -> shouldnt $ "unknown referenced vtable " ++ show ispec
                Just Nothing -> impls
                Just (Just mod) -> Map.insert ispec mod impls
        externalImpls = Set.foldl' addReferenced Map.empty referenced
    mapM_ (uncurry importVTable) $ Map.toList externalImpls
    reexitModule


compileVTable :: Int -> TraitImplSpec -> Compiler (Int, StructID)
compileVTable index ispec = do
    logMsg Clause $ "Compiling local vtable for trait impl " ++ show ispec
    thisMod <- getModuleSpec
    implementations <- implComponents ispec
    let methodCounts = length . componentProcs <$> implementations
        offsets = init $ scanl (+) 0 methodCounts
        totalMethods = sum methodCounts
        constraints = constraintSlots implementations
    adapters <- forM (zip offsets implementations) $ \(offset, component) -> do
        -- The word offset of each constraint from the component's first method
        let slots =
                [ (own, totalMethods - offset + index)
                | (own, inHost) <- componentConstraints component
                , Just index <- [List.elemIndex inHost constraints]
                ]
        adaptTraitImplProcs (componentImpl component) slots $
            componentProcs component
    let procSpecs' = concat adapters
        components = zipWith3
            (VTableComponent . componentRequest)
            implementations offsets methodCounts
    updateModImplementation $ \imp -> imp {
        modVTableProcs = Map.insert ispec procSpecs' (modVTableProcs imp) }
    let sz = wordSizeBytes * length procSpecs'
        values = List.map FnPointerStructMember procSpecs'
    structId <- recordConstStruct
            (VTableInfo sz values False index ispec thisMod components constraints) Nothing
    return (index, structId)


-- |Return the procedure specs to store in a locally-defined vtable.  A concrete
-- implementation can have a different ABI from the corresponding abstract
-- method because abstract type variables use defaultTypeRepresentation.  When
-- that happens, store a generated adapter in the vtable instead.
adaptTraitImplProcs :: TraitImplSpec -> [(VTableConstraint, Int)] -> [ProcSpec]
                    -> Compiler [ProcSpec]
adaptTraitImplProcs ispec@(TraitImplSpec trait typ) slots procSpecs = do
    absProcs <- List.map fst <$> abstractProcs trait
    unless (sameLength absProcs procSpecs) $
        shouldnt $ "vtable proc count mismatch for " ++ show ispec
            ++ ": abstract procs " ++ show absProcs
            ++ ", implementation procs " ++ show procSpecs
    zipWithM (adaptTraitImplProc ispec slots) absProcs procSpecs


adaptTraitImplProc :: TraitImplSpec -> [(VTableConstraint, Int)] -> ProcSpec -> ProcSpec
                   -> Compiler ProcSpec
adaptTraitImplProc ispec slots absProcSpec implProcSpec = do
    absProcDef <- getProcDef absProcSpec
    implProcDef <- getProcDef implProcSpec
    let adapterParams = vtableSlotParams ispec absProcDef
    generateAdapter ispec slots absProcDef adapterParams
        implProcSpec implProcDef


-- |The ABI used by a virtual call through a vtable slot: ordinary parameters,
-- followed by the dispatch vtable and then the method's other vtables.
vtableSlotParams :: TraitImplSpec -> ProcDef -> [PrimParam]
vtableSlotParams (TraitImplSpec trait _) absProcDef =
    procOrdinaryABIParams absProcDef ++ methodVTableParams layout
  where
    traitMod = trustFromJust "vtableSlotParams trait module" $ typeModule trait
    layout = methodVTableLayout traitMod absProcDef


-- |Split an abstract method's vtables into the single dispatch vtable and the
-- vtables that the method forwards independently. Type checking establishes
-- the singleton invariant; checking it here keeps the ABI layout explicit.
methodVTableLayout :: ModSpec -> ProcDef -> (TypeVarBound, [TypeVarBound])
methodVTableLayout dispatchTraitMod procDef =
    case List.partition (isDispatchVTableBound dispatchTraitMod)
            (procBoundedTypeParams procDef) of
        ([dispatch], forwarded) -> (dispatch, forwarded)
        (dispatches, _) -> shouldnt $
            "methodVTableLayout: expected one dispatch bound for trait module "
                ++ showModSpec dispatchTraitMod ++ ", got " ++ show dispatches


-- |Test whether a bounded type parameter uses the trait whose method is being
-- dispatched. Trait types are defined by their dedicated trait modules.
isDispatchVTableBound :: ModSpec -> TypeVarBound -> Bool
isDispatchVTableBound dispatchTraitMod (_, bound) =
    typeModule bound == Just dispatchTraitMod


-- |Construct the vtable parameters for a method slot. Slot zero after the
-- ordinary parameters is always the dispatch vtable; forwarded vtables follow
-- in their declaration order.
methodVTableParams :: (TypeVarBound, [TypeVarBound]) -> [PrimParam]
methodVTableParams (_, forwardedBounds) =
    vtableParam 0 : vtableParamsFor 1 forwardedBounds


-- |Return the canonical primitive ABI parameters for the source-level ordinary
-- parameters of a proc.
procOrdinaryABIParams :: ProcDef -> [PrimParam]
procOrdinaryABIParams =
    compileABIParams . (content <$>) . procProtoParams . procProto


-- |Convert source-level parameters to their canonical primitive ABI shape,
-- independent of the SSA numbering used by a compiled proc body.
compileABIParams :: [Param] -> [PrimParam]
compileABIParams = concatMap compileABIParam
  where
    compileABIParam (Param name ty flow ftype) =
        [PrimParam (PrimVarName name 0) ty FlowIn ftype (ParamInfo False emptyGlobalFlows)
            | flowsIn flow]
        ++
        [PrimParam (PrimVarName name (outNum flow)) ty FlowOut ftype (ParamInfo False emptyGlobalFlows)
            | flowsOut flow]
    outNum flow = if flowsIn flow then 1 else 0


generateAdapter :: TraitImplSpec -> [(VTableConstraint, Int)] -> ProcDef -> [PrimParam]
                -> ProcSpec -> ProcDef -> Compiler ProcSpec
generateAdapter ispec slots absProcDef adapterParams implProcSpec implProcDef = do
    adapterMod <- getModuleSpec
    gFlows <- getProcGlobalFlows implProcSpec
    let adapterOrdinaryParams = procOrdinaryABIParams absProcDef
        implOrdinaryParams = procOrdinaryABIParams implProcDef
    unless (sameLength adapterOrdinaryParams implOrdinaryParams) $
        shouldnt $ "adapter ordinary param count mismatch for "
            ++ show implProcSpec ++ ": abstract params "
            ++ show adapterOrdinaryParams ++ ", implementation params "
            ++ show implOrdinaryParams
    bridges <- zipWith3M adapterArgBridge [0..]
        adapterOrdinaryParams implOrdinaryParams
    let (preCasts, implOrdinaryArgs, postCasts) = unzip3 bridges
    (vtablePrims, implVTableArgs) <-
        resolveImplVTableArgs ispec slots absProcDef implProcDef adapterParams
    let implCallArgs = implOrdinaryArgs ++ implVTableArgs
    let adapterName = procName absProcDef ++ adapterNamePostfix
        proto = PrimProto adapterName adapterParams
            $ makeGlobalFlows (zip [0..] adapterParams)
                (procProtoResources $ procProto absProcDef)
        body = ProcBody
            (concat preCasts
                ++ (Unplaced <$> vtablePrims)
                ++ [Unplaced $ PrimCall 0 implProcSpec (procImpurity implProcDef)
                    implCallArgs gFlows]
                ++ concat postCasts)
            NoFork
        pSpec = ProcSpec adapterMod adapterName 0 generalVersion
        adapter = ProcDef adapterName (ProcProto adapterName [] [])
            (ProcDefPrim pSpec proto body emptyProcAnalysis Map.empty)
            Nothing 0 1 Map.empty Private Nothing (procDetism implProcDef)
            NoInline (procImpurity implProcDef) AdapterProc
            (initSuperprocSpec Private) Map.empty [] 0 Set.empty
    adapterSpec <- addProcDef adapter `inModule` adapterMod
    updateProcDef
        (\proc -> case procImpln proc of
            prim@ProcDefPrim{} -> proc {
                procImpln = prim { procImplnProcSpec = adapterSpec } }
            _ -> proc)
        adapterSpec
    logMsg Clause $ "Generated vtable adapter " ++ show adapterSpec
        ++ " for " ++ show implProcSpec ++ " in " ++ show ispec
    return adapterSpec


-- |Bridge one ordinary adapter parameter to the corresponding implementation
-- parameter.  The adapter exposes the vtable slot ABI, so any concrete
-- implementation type with a different source type must be reached through an
-- LPVM cast or, for wide concrete values in generic slots, a box/unbox.
adapterArgBridge :: Int -> PrimParam -> PrimParam
                 -> Compiler ([Placed Prim], PrimArg, [Placed Prim])
adapterArgBridge idx adapterParam implParam
    | primParamFlow adapterParam /= primParamFlow implParam =
        shouldnt $ "adapter param flow mismatch: " ++ show adapterParam
            ++ " vs " ++ show implParam
    | primParamType adapterParam == primParamType implParam =
        return ([], primParamToArg adapterParam, [])
    | otherwise = do
        implSize <- typeRepSize <$> typeRepresentation implTy
        let useBox = typeNeedsBoxing adapterTy && implSize > wordSize
            implSizeBytes = ArgInt (fromIntegral $ implSize `ceilDiv` byteBits) intType
            zero = ArgInt 0 intType
        return $ case (primParamFlow implParam, useBox) of
            (FlowIn, True) ->
                ([Unplaced $ PrimForeign "lpvm" "access" []
                    [adapterIn, zero, implSizeBytes, zero, implOut]], implIn, [])
            (FlowIn, False) ->
                ([Unplaced $ primCast implOut adapterIn], implIn, [])
            (FlowOut, True) ->
                ([]
                , implOut
                , [ Unplaced $ PrimForeign "lpvm" "alloc" []
                        [implSizeBytes, adapterBoxOut]
                  , Unplaced $ PrimForeign "lpvm" "mutate" []
                        [adapterBoxIn, adapterOut, zero, zero, implSizeBytes, zero, implIn]
                  ])
            (FlowOut, False) ->
                ([], implOut, [Unplaced $ primCast adapterOut implIn])
            (flow, _) ->
                shouldnt $ "unexpected adapter param flow " ++ show flow
  where
    adapterTy = primParamType adapterParam
    implTy = primParamType implParam
    implFlowType = primParamFlowType implParam
    tmpName = PrimVarName
        (primVarName (primParamName implParam) ++ adapterNamePostfix ++ show idx)
        0
    boxName = PrimVarName
        (primVarName (primParamName adapterParam) ++ adapterNamePostfix ++ "box" ++ show idx)
        0
    implIn = ArgVar tmpName implTy FlowIn implFlowType False
    implOut = ArgVar tmpName implTy FlowOut implFlowType False
    adapterIn = primParamToArg adapterParam
    adapterOut = primParamToArg adapterParam
    adapterBoxIn = ArgVar boxName AnyType FlowIn Ordinary False
    adapterBoxOut = ArgVar boxName AnyType FlowOut Ordinary False


-- |Build the vtable arguments passed from an adapter to its concrete
-- implementation.  Each is loaded from the constraint slot for the same type
-- variable and trait, if there is one; otherwise it is one of the adapter's own
-- vtables.  Slots are word offsets from the dispatch vtable.
resolveImplVTableArgs :: TraitImplSpec -> [(VTableConstraint, Int)] -> ProcDef -> ProcDef
                  -> [PrimParam] -> Compiler ([Prim], [PrimArg])
resolveImplVTableArgs (TraitImplSpec trait typ) slots absProcDef implProcDef adapterParams = do
    -- The implementation's type variables are unrelated to those of the trait
    -- impl and the abstract method, so relate them by matching the procs'
    -- parameters.
    expected <- traitImplProcProto
        (TraitImplSpec (renameImplVars trait) (renameImplVars typ)) absProcDef
    let bindings = List.foldl'
            (\known (implTy, ty) -> fromMaybe known $ bindTypeVars known implTy ty)
            Map.empty
            $ zip (ordinaryParamTypes $ procProto implProcDef)
                  (ordinaryParamTypes expected)
        inAdapter = clearTypeVarBounds . substituteTypeVars bindings
        vtableArg index (name, bound) =
            constraintArg index (inAdapter $ TypeVariable name Set.empty, inAdapter bound)
        (prims, args) = unzip $ zipWith vtableArg [0..]
            $ procBoundedTypeParams implProcDef
    return (concat prims, args)
  where
    dispatchTraitMod = trustFromJust "resolveImplVTableArgs trait module" $
        typeModule trait
    (_, forwardedBounds) = methodVTableLayout dispatchTraitMod absProcDef
    vtableParams = List.filter ((== VTable) . primParamFlowType) adapterParams
    (dispatchParam, forwardedParams) = case vtableParams of
        dispatch:forwarded
            | sameLength forwarded forwardedBounds ->
                (dispatch,
                 [ ((TypeVariable name Set.empty, clearTypeVarBounds bound), param)
                 | ((name, bound), param) <- zip forwardedBounds forwarded ])
        _ -> shouldnt "resolveImplVTableArgs: vtable parameter layout mismatch"
    dispatchArg = primParamToArg dispatchParam
    renamedSlots =
        [ ((renameImplVars ty, renameImplVars bound), slot)
        | ((ty, bound), slot) <- slots ]
    constraintArg :: Int -> VTableConstraint -> ([Prim], PrimArg)
    constraintArg index wanted@(_, bound)
        | Just slot <- findConstraint wanted renamedSlots =
            let name = PrimVarName
                    (vtableNamePrefix ++ adapterNamePostfix ++ show index) 0
                out = ArgVar name (Representation CPointer) FlowOut VTable False
                input = out { argVarFlow = FlowIn }
                offset = ArgInt (fromIntegral $ slot * wordSizeBytes) intType
                size = ArgInt (fromIntegral wordSizeBytes) intType
                zero = ArgInt 0 intType
                access = PrimForeign "lpvm" "access" []
                    [setArgType (Representation Pointer) dispatchArg,
                     offset, size, zero, out]
            in ([access], input)
        | Just param <- findConstraint wanted forwardedParams =
            ([], primParamToArg param)
        | typeModule bound == Just dispatchTraitMod = ([], dispatchArg)
        | otherwise = shouldnt $
            "missing vtable for constraint " ++ show wanted ++ " of "
                ++ procName implProcDef
    -- Prefer an exact match over one whose trait has different type variables.
    findConstraint wanted@(ty, bound) candidates =
        case List.lookup wanted candidates of
            Just found -> Just found
            Nothing -> listToMaybe
                [ found | ((ty', bound'), found) <- candidates
                        , ty' == ty && sameTraitConstraint bound' bound ]
    ordinaryParamTypes proto =
        [ paramType param | param <- content <$> procProtoParams proto
                          , paramFlowType param == Ordinary ]


-- |Rename the type variables of a trait impl, which are canonical, so that they
-- can't be confused with those of a proc.
renameImplVars :: TypeSpec -> TypeSpec
renameImplVars ty@TypeVariable{typeVariableName=name, typeVariableBounds=bounds} =
    ty { typeVariableName = RealTypeVar $ specialName2 "impl" $ show name
       , typeVariableBounds = Set.map renameImplVars bounds }
renameImplVars ty@TypeSpec{typeParams=params} =
    ty { typeParams = renameImplVars <$> params }
renameImplVars ty@HigherOrderType{higherTypeParams=flows} =
    ty { higherTypeParams =
            [flow { typeFlowType = renameImplVars $ typeFlowType flow } | flow <- flows] }
renameImplVars ty = ty


-- |A synthetic output parameter carrying the test result
testOutParam :: Param
testOutParam = Param outputStatusName boolType ParamOut Ordinary


-- |Log a message, if we are logging clause generation.
logClause :: String -> ClauseComp ()
logClause s = lift $ logMsg Clause s

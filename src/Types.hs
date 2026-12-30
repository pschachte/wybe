--  File     : Types.hs
--  Author   : Peter Schachte
--  Purpose  : Type checker/inferencer for Wybe
--  Copyright: (c) 2012 Peter Schachte.  All rights reserved.
--  License  : Licensed under terms of the MIT license.  See the file
--           : LICENSE in the root directory of this project.

{-# LANGUAGE TupleSections #-}
{-# LANGUAGE FlexibleContexts #-}

-- |Support for type checking/inference.
module Types (validateModExportTypes, validateTraitMethodDeclarations,
              typeCheckTraitDefaults, typeCheckModSCC) where


import           AST
import           Debug.Trace
import           Control.Monad
import           Control.Monad.State
import           Control.Monad.Extra (ifM, concatMapM)
import           Data.Graph
import           Data.List           as List
import           Data.Map            as Map
import           Data.Maybe          as Maybe
import           Data.Either         as Either
import           Data.Set            as Set
import           UnivSet             as USet
import           Data.Tuple.Select
import           Data.Tuple.Extra    ((***))
import           Data.Foldable
import           Data.Bifunctor
import           Data.Functor        ((<&>))
import           Data.Function       (on)
import           Options             (LogSelection (Types))
import           Resources
import           Flatten             (flattenProcBody)
import           Util
import           Config
import           Snippets
import           LLVM                (llvmMapBinop, llvmMapUnop, BinOpInfo(..))
import Data.Tuple.HT (mapSnd)


----------------------------------------------------------------
--     Validating Proc Parameter and Body Type Declarations
----------------------------------------------------------------


-- |The state of validating the declared types of a proc: first its parameter
-- types, then the type annotations in its body.
data ValidatorState = ValidatorState {
    validatorTraitTypeVars :: TraitTypeVars,
                            -- ^ The type variables introduced for trait types,
                            -- shared across the whole proc, and the number of
                            -- the next faux type variable
    validatorSeenTypeVars :: Set TypeVarName,
                            -- ^ The type variables occurring so far, for the
                            -- rule that trait bounds go on the first occurrence
    validatorParamTypeVars :: Set TypeVarName,
                            -- ^ The type variables of the proc's parameters;
                            -- set once the parameters have been validated
    validatorLocalTypeVars :: Map TypeVarName TypeSpec
                            -- ^ The faux type variable, with its bounds,
                            -- standing for each type variable that first
                            -- occurs in the body
}


-- |Validation of the declared types of a proc.
type Validator = StateT ValidatorState Compiler


-- |Check declared types of exported procs for the specified module.
-- This doesn't check that the types are correct vis-a-vis the
-- definition, just that the declared types are valid types, and it
-- updates the types to their fully-module-qualified versions.
validateModExportTypes :: ModSpec -> Compiler ()
validateModExportTypes thisMod = do
    logTypes $ "**** Validating parameter types in module " ++
           showModSpec thisMod
    reenterModule thisMod
    procs <- getModuleImplementationField (Map.toAscList . modProcs)
    procs' <- mapM (uncurry validateProcDefsTypes) procs
    updateModImplementation (\imp -> imp { modProcs = Map.fromAscList procs'})
    loggedFinishModule thisMod


loggedFinishModule :: ModSpec -> Compiler ()
loggedFinishModule thisMod = do
    reexitModule
    logTypes $ "**** Re-exiting module " ++ showModSpec thisMod
    return ()


validateProcDefsTypes :: Ident -> [ProcDef] -> Compiler (Ident,[ProcDef])
validateProcDefsTypes name defs = do
    defs' <- mapM (validateProcDefTypes name) defs
    return (name, defs')


validateProcDefTypes :: Ident -> ProcDef -> Compiler ProcDef
validateProcDefTypes name def = do
    let public = procVis def == Public
    let pos = procPos def
    let proto = procProto def
    let params = procProtoParams proto
    let tvarCount = procFauxTypeVarCount def
    logTypes $ "Validating def of " ++ showProcName name
    let initState = ValidatorState (TraitTypeVars Map.empty tvarCount)
                                   Set.empty Set.empty Map.empty
    ((params', impln'), finalState) <- flip runStateT initState $ do
        checkFirstOccurrences pos $ paramType . content <$> params
        params' <- traverse (updatePlacedM $ validateParam name pos public)
                    params
        modify $ \s -> s { validatorParamTypeVars = validatorSeenTypeVars s }
        impln' <- case procImpln def of
            ProcDefSrc body ->
                ProcDefSrc <$> mapBodyTypesPosM validateBodyType body
            impln -> return impln
        return (params', impln')
    boundedTypeParams <- minimiseTypeVarBounds $ getBoundedTypeParams params'
    return $ def { procProto = proto { procProtoParams = params' }
                 , procImpln = impln'
                 , procFauxTypeVarCount = traitTypeVarCounter
                                        $ validatorTraitTypeVars finalState
                 , procBoundedTypeParams = boundedTypeParams
                 , procAnnotatedParams = Set.fromList
                    [paramName param | param <- content <$> params
                                     , paramType param /= AnyType] }


validateParam :: Ident -> OptPos -> Bool -> Param -> Validator Param
validateParam pname ppos public param = do
    let ty = paramType param
    lift $ checkDeclIfPublic pname ppos public ty
    logValidator $ "Checking type " ++ show ty ++ " of param " ++ show param
    ty' <- validateParamType ppos ty
    let param' = param { paramType = ty' }
    logValidator $ "Param is " ++ show param'
    return param'


validateParamType :: OptPos -> TypeSpec -> Validator TypeSpec
validateParamType ppos ty = do
    ty' <- lift $ lookupType "proc declaration" ppos ty
    lift $ validateTypeVarBoundsIn ppos ty'
    ty'' <- traitTypesToSharedTypeVars ty'
    lift $ addImpliedBounds ty''


-- |Validate and canonicalise a type annotation in a proc body.  A trait type
-- means the same type variable as that trait type in the proc's parameters.
-- A type variable first occurring in the body may be given trait bounds there,
-- and stands for whatever type the body requires, which must satisfy those
-- bounds.  Trait bounds are only allowed on the first occurrence of a type
-- variable, counting its occurrences in the proc's parameters.
validateBodyType :: OptPos -> TypeSpec -> Validator TypeSpec
validateBodyType _ AnyType = return AnyType
validateBodyType pos ty = do
    ty' <- lift $ lookupType "type annotation" pos ty
    lift $ validateTypeVarBoundsIn pos ty'
    checkFirstOccurrences pos [ty']
    ty'' <- localiseTypeVars ty'
    ty''' <- traitTypesToSharedTypeVars ty''
    lift $ addImpliedBounds ty'''


-- |Report each type variable given trait bounds on an occurrence other than
-- its first in the specified types, counting the occurrences already seen in
-- the proc, and record the type variables occurring in the types.
checkFirstOccurrences :: OptPos -> [TypeSpec] -> Validator ()
checkFirstOccurrences pos tys = do
    seen <- gets validatorSeenTypeVars
    let (seen', repeated) = repeatedTypeVarBoundsFrom seen tys
    lift $ forM_ repeated $ errmsg pos . repeatedTypeVarBoundMsg
    modify $ \s -> s { validatorSeenTypeVars = seen' }


-- |Replace each trait type within a type with a type variable bounded by that
-- trait, using the same type variable for a trait wherever it occurs in the
-- proc.
traitTypesToSharedTypeVars :: TypeSpec -> Validator TypeSpec
traitTypesToSharedTypeVars ty = do
    traitVars <- gets validatorTraitTypeVars
    (ty', traitVars') <- lift $ runStateT (traitTypesToTypeVars ty) traitVars
    modify $ \s -> s { validatorTraitTypeVars = traitVars' }
    return ty'


-- |Replace each type variable first occurring in the proc body with a faux
-- type variable, so that type inference may bind it.  Every occurrence gets
-- the bounds given at the first occurrence, so the bounds are checked
-- whichever occurrence is unified first.
localiseTypeVars :: TypeSpec -> Validator TypeSpec
localiseTypeVars ty@TypeVariable{typeVariableName=name@RealTypeVar{},
                                 typeVariableBounds=bounds} = do
    isParamVar <- gets $ Set.member name . validatorParamTypeVars
    local <- gets $ Map.lookup name . validatorLocalTypeVars
    case local of
        _ | isParamVar -> return ty
        Just var -> return var
        Nothing -> do
            var <- (`TypeVariable` bounds) . FauxTypeVar <$> nextFauxTypeVar
            modify $ \s -> s { validatorLocalTypeVars =
                                Map.insert name var $ validatorLocalTypeVars s }
            return var
localiseTypeVars ty@TypeSpec{typeParams=params} = do
    params' <- mapM localiseTypeVars params
    return ty { typeParams = params' }
localiseTypeVars ty@HigherOrderType{higherTypeParams=flows} = do
    tys <- mapM (localiseTypeVars . typeFlowType) flows
    return ty { higherTypeParams = zipWith setTypeFlowType tys flows }
localiseTypeVars ty = return ty


-- |Allocate the number of a new faux type variable.
nextFauxTypeVar :: Validator Int
nextFauxTypeVar = do
    traitVars <- gets validatorTraitTypeVars
    let next = traitTypeVarCounter traitVars
    modify $ \s -> s { validatorTraitTypeVars =
                        traitVars { traitTypeVarCounter = next + 1 } }
    return next


-- |Add the prerequisites of every type variable bound within a type to the
-- bounds of that type variable.
addImpliedBounds :: TypeSpec -> Compiler TypeSpec
addImpliedBounds ty@TypeSpec{typeParams=params} = do
    params' <- mapM addImpliedBounds params
    return ty{typeParams=params'}
addImpliedBounds ty@(TypeVariable _ bounds) = do
    implied <- concat <$> mapM allTraitPrerequisites (Set.toAscList bounds)
    return ty{typeVariableBounds = bounds `Set.union` Set.fromList implied}
addImpliedBounds ty@HigherOrderType{higherTypeParams=tfs} = do
    types' <- mapM (addImpliedBounds . typeFlowType) tfs
    return ty{higherTypeParams=zipWith setTypeFlowType types' tfs}
addImpliedBounds ty = return ty


-- |Check the bounds of every type variable within a type.
validateTypeVarBoundsIn :: OptPos -> TypeSpec -> Compiler ()
validateTypeVarBoundsIn ppos TypeSpec{typeParams=params} =
    mapM_ (validateTypeVarBoundsIn ppos) params
validateTypeVarBoundsIn ppos (TypeVariable _ bounds) =
    validateTypeVarBounds ppos bounds
validateTypeVarBoundsIn ppos HigherOrderType{higherTypeParams=tfs} =
    mapM_ (validateTypeVarBoundsIn ppos . typeFlowType) tfs
validateTypeVarBoundsIn _ _ = return ()


validateTypeVarBounds :: OptPos -> Set TraitSpec -> Compiler ()
validateTypeVarBounds ppos bounds =
    mapM_ validateTypeVarBound $ Set.toAscList bounds
  where
    validateTypeVarBound bound = do
        validTrait <- isTraitType bound
        unless (validTrait || bound == InvalidType) $
            message Error
                ("Invalid type variable bound: " ++ show bound ++ " is not a trait")
                ppos


checkDeclIfPublic :: Ident -> OptPos -> Bool -> TypeSpec -> Compiler ()
checkDeclIfPublic pname ppos public ty =
    when (public && ty == AnyType) $
        message Error ("Public proc " ++ pname ++
                        " with undeclared parameter or return type") ppos


getBoundedTypeParams :: [Placed Param] -> [TypeVarBound]
getBoundedTypeParams params = concatMap boundedParams typeVarNames
  where
    paramTypes = paramType . content <$> params
    typeVarNames = List.nub $ concatMap typeVarNamesIn paramTypes
    allBounds = Map.unionsWith Set.union $ declaredTypeVarBounds <$> paramTypes
    boundedParams name =
        [(name, bound) | bound <- Set.toAscList $
            Map.findWithDefault Set.empty name allBounds]


-- |Drop a bound when another bound on the same variable implies it.  This is
-- what lets a derived-trait vtable parameter stand in for all prerequisites.
minimiseTypeVarBounds :: [TypeVarBound] -> Compiler [TypeVarBound]
minimiseTypeVarBounds bounds = filterM keep bounds
  where
    keep (name, bound) = not . or <$> mapM (implies bound)
        [other | (otherName, other) <- bounds,
            otherName == name, not $ sameTraitConstraint other bound]
    implies required other = any (sameTraitConstraint required) <$>
        allTraitPrerequisites other


-- |Return the type variable names in a type, preserving their occurrence order.
typeVarNamesIn :: TypeSpec -> [TypeVarName]
typeVarNamesIn TypeVariable{typeVariableName=name} = [name]
typeVarNamesIn TypeSpec{typeParams=params} = concatMap typeVarNamesIn params
typeVarNamesIn HigherOrderType{higherTypeParams=flows} =
    concatMap (typeVarNamesIn . typeFlowType) flows
typeVarNamesIn _ = []


-- |Collect the bounds stated directly on type variables within a type.
declaredTypeVarBounds :: TypeSpec -> Map TypeVarName (Set TraitSpec)
declaredTypeVarBounds TypeVariable{typeVariableName=name,typeVariableBounds=bounds} =
    Map.singleton name bounds
declaredTypeVarBounds TypeSpec{typeParams=params} =
    Map.unionsWith Set.union $ declaredTypeVarBounds <$> params
declaredTypeVarBounds HigherOrderType{higherTypeParams=flows} =
    Map.unionsWith Set.union $ declaredTypeVarBounds . typeFlowType <$> flows
declaredTypeVarBounds _ = Map.empty


----------------------------------------------------------------
-- BEGIN MAJOR DOC
-- ###                 Type Checking Module SCCs
--
-- Our type inference is flow sensitive, that is, types flow from callees to
-- callers, but not vice versa.  Therefore, types must be uniquely determined by
-- proc definitions.
--
-- Because submodules in a file automatically have access to all items (even
-- private ones) in their supermodule, submodules in that file are considered to
-- depend on their supermodules.  Likewise, supermodules automatically import
-- everything exported by their submodules in the same file, so supermodules
-- depend on their submodules. This means all modules in a given file are always
-- in the same module dependency SCC.  Since SCCs are type checked in
-- topological order, this ensures that all proc calls can only refer to procs
-- that have already been type checked or are defined in the current SCC.
--
-- Type checking is responsible for overloading resolution, therefore during
-- type checking, there may be multiple possible procs that could be referenced
-- by an individual call.  To support this, we use a type RoughProcSpec which
-- represents a proc as best we are able to identify it.  This is only used
-- during type checking to determine potential call graph SCCs.  Type
-- checking/inference is then performed bottom-up by potential call graph SCC.
--
-- Handling of resources here is a little tricky, because resources in lower
-- SCCs will have been transformed into parameters, but resources in the current
-- SCC will not have been transformed.  This problem is unavoidable because types
-- must be determined (so that overloading can be resolved) before resources can
-- be transformed.  Therefore, type checking must be prepared to handle both
-- calls that have had resources transformed to parameters and calls that
-- haven't.

-- END MAJOR DOC
----------------------------------------------------------------

-- |Specify as much as we know about the proc referred to by a proc call
data RoughProcSpec = RoughProc {
    roughModule  :: ModSpec,   -- the module specified in the call
    roughName    :: ProcName   -- the proc name specified in the call
} deriving (Eq,Ord)

instance Show RoughProcSpec where
    show (RoughProc mod name) = maybeModPrefix mod ++ name


-- |Type check a single module dependency SCC.
typeCheckModSCC :: [ModSpec] -> Compiler ()
typeCheckModSCC scc = do
    logTypes $ "**** Type checking modules " ++ showModSpecs scc

    procs <- concat <$> mapM modProcsDefs scc
    let procs' = List.map (second (List.filter (not . isInstantiatedDefaultProc))) procs
    let unresolved = [(spec, spec,
              Set.elems $ Set.unions
              $ List.map (localBodyProcs . procImpln) procDefs)
             | (spec,procDefs) <- procs']
    resolutions <- mapM (resolveCalls $ Set.fromList scc) unresolved
    let ordered = stronglyConnComp resolutions
    logTypes $ "**** Strongly connected components:\n" ++
      intercalate "\n"
       (List.map (("    " ++) . intercalate ", " . List.map show . sccElts)
       ordered)
    procErrs <- concat <$> mapM typecheckProcSCC ordered
    traitErrs <- concat <$> mapM typecheckLocalTraitImpls scc
    importedTraitErrs <- concat <$> mapM checkImportedTraitImpls scc
    mapM_ (queueMessage . typeErrorMessage)
        (procErrs ++ traitErrs ++ importedTraitErrs)


-- |Reject concrete procedures in a trait module that duplicate an abstract
-- method. Such bodies must be attached to the abstract declaration.
validateTraitMethodDeclarations :: ModSpec -> Compiler ()
validateTraitMethodDeclarations modspec = do
    trait <- getModule modTrait `inModule` modspec
    unless (isNothing trait) $ do
        defs <- concat . Map.elems <$> getModuleImplementationField modProcs
            `inModule` modspec
        let abstracts = List.filter (isJust . procAbstract) defs
            concrete = List.filter (\def ->
                isNothing (procAbstract def) && not (isInstantiatedDefaultProc def)) defs
            duplicates def abstract = procName def == procName abstract
                && matchProcSignatures def abstract
            conflicts = List.filter (\def -> any (duplicates def) abstracts) concrete
        forM_ conflicts $ \def ->
                message Error
                    ("Concrete procedure " ++ procName def
                    ++ " duplicates an abstract trait method; attach its body "
                    ++ "with `default` on the abstract declaration instead")
                    (procPos def)


-- |Return the module, name, and defn of all procs in the specified module
modProcsDefs :: ModSpec -> Compiler [(RoughProcSpec,[ProcDef])]
modProcsDefs mod =
    List.map (first (RoughProc mod)) <$>
    (getModuleImplementationField (Map.toList . modProcs) `inModule` mod)


-- |Typecheck attached default bodies once, in the lexical context of the
-- trait that declares them.
typeCheckTraitDefaults :: ModSpec -> Compiler ()
typeCheckTraitDefaults modspec = do
    reenterModule modspec
    procs <- getModuleImplementationField (Map.toAscList . modProcs)
    checked <- mapM checkNamedProcs procs
    updateImplementation $ \imp -> imp { modProcs = Map.fromAscList checked }
    reexitModule
  where
    checkNamedProcs (name, defs) =
        (name,) <$> zipWithM checkTemplate [0..] defs

    checkTemplate procID abstract =
        case procAbstract abstract >>= absProcDefault of
          Nothing -> return abstract
          Just body -> do
            -- Check this as a real body so all outputs and resources must be
            -- produced, while retaining the abstract prototype and its trait
            -- bounds as the generic checking environment.
            let source = abstract {
                    procImpln = ProcDefSrc body,
                    procAbstract = Nothing,
                    procVis = Private }
            flattened <- flattenProcBody source procID
            (typed, errs) <- checkUntilStable flattened
            mapM_ (queueMessage . typeErrorMessage) errs
            let typedBody = case procImpln typed of
                    ProcDefSrc stmts -> stmts
                    _ -> shouldnt "typeCheckTraitDefaults: non-source body"
            let info = trustFromJust "typeCheckTraitDefaults" $
                    procAbstract abstract
            return abstract {
                procAbstract = Just info {
                    absProcDefault = Just typedBody,
                    absProcDefaultTmpCount = procTmpCount typed } }

    checkUntilStable def = do
        ((def', again), typing) <- runStateT (typecheckProcDecl' def)
            $ initTyping def modspec
        let errs = typingErrs typing
        if again && List.null errs
            then checkUntilStable def'
            else return (def', errs)


-- |Work out all the possible resolutions of all the calls in dependency triple.
resolveCalls :: Set ModSpec -> (RoughProcSpec,RoughProcSpec,[RoughProcSpec])
             -> Compiler (RoughProcSpec,RoughProcSpec,[RoughProcSpec])
resolveCalls mods (spec,spec2,deps) = do
    let m = roughModule spec
    deps' <- concat <$> mapM (callResolutions m mods) deps
    return (spec,spec2,deps')


-- |Find all rough procs that a call could be referring to, given the module in
-- which the call appears, filtered to include only procs in the specified list
-- of modules, all of which are imported into the context module.  The
-- RoughProcSpec of the call may not include a module spec, but the specified
-- context will be a proper ModSpec.
callResolutions :: ModSpec -> Set ModSpec -> RoughProcSpec
                -> Compiler [RoughProcSpec]
callResolutions context mods (RoughProc m name) = do
    pspecs <- callTargets m name `inModule` context
    return [RoughProc m name
           | ProcSpec m name _ _ <- pspecs
           , m `Set.member` mods
           ]


----------------------------------------------------------------
--                       Supporting Type Errors
----------------------------------------------------------------

-- |Either something or some type errors
data MaybeErr t = OK t | Err [TypeError]
    deriving (Eq,Show)


-- |A concrete, same-named procedure that was considered for a trait slot,
-- together with the expected signature and any errors from type matching.
data TraitImplMismatch = TraitImplMismatch {
    traitImplExpected :: CallInfo,
    traitImplActual   :: CallInfo,
    traitImplErrors   :: [TypeError]
} deriving (Eq, Ord)


-- |Return a list of the errors in the supplied MaybeErr
errList :: MaybeErr t -> [TypeError]
errList (OK _) = []
errList (Err lst) = lst


-- |Return a list of the payloads of all the OK elements of the input list
catOKs :: [MaybeErr t] -> [t]
catOKs lst = let toMaybe (OK a) =  Just a
                 toMaybe (Err _) = Nothing
             in  Maybe.mapMaybe toMaybe lst


-- |The reason a variable is given a certain type
data TypeError = ReasonMessage Message
                   -- ^Error originating from Message
               | ReasonParam ProcName Int OptPos
                   -- ^Formal param type/flow inconsistent
               | ReasonOutputUndef ProcName Ident OptPos
                   -- ^Output param not defined by proc body
               | ReasonUndef ProcName ProcName OptPos
                   -- ^Call to unknown proc
               | ReasonArgType Bool ProcName Int OptPos
                   -- ^Actual param type inconsistent
               | ReasonCond OptPos
                   -- ^Conditional expression not bool
               | ReasonArgFlow ProcName Int OptPos
                   -- ^Input param with undefined argument variable
               | ReasonUndefinedFlow ProcName OptPos
                   -- ^Call argument flow does not match any definition
               | ReasonOverload [String] OptPos
                   -- ^Multiple procs with same types/flows
               | ReasonWarnMultipleMatches CallInfo [CallInfo] OptPos
                   -- ^Warn multiple procs with same types/flows
                   -- XXX remove when handling multiple matches is better defined
               | ReasonAmbig ProcName OptPos [(VarName,[TypeSpec])]
                   -- ^Proc defn has ambiguous types
               | ReasonArity ProcName ProcName OptPos Int Int
                   -- ^Call to proc with wrong arity
               | ReasonBadReification ProcName OptPos
                   -- ^Attempt to reify a semidet proc with outputs
               | ReasonUndeclared ProcName OptPos
                    -- ^Public proc with some undeclared types
               | ReasonUnsatisfiedBound ProcName VarName TypeVarName TraitSpec OptPos
                    -- ^A type variable of an annotated parameter was required
                    -- to implement a trait its declared bounds don't guarantee
                   -- ^Public proc with some undeclared types
               | ReasonEqual Exp Exp OptPos
                   -- ^Expression types should be equal
               | ReasonExpType Exp TypeSpec OptPos
                   -- ^Expression should have a Boolean type
               | ReasonHigher ProcName ProcName OptPos
                   -- ^ Expression does not have correct higher type
               | ReasonHigherFlow ProcName ProcName Int FlowDirection FlowDirection OptPos
                   -- ^ Expression does not have correct higher type
               | ReasonPartialFlow ProcName ProcName Int FlowDirection OptPos
                   -- ^ ProcSpec does not have the correct type, in context
               | ReasonDeterminism String Ident Determinism Determinism OptPos
                   -- ^Calling a proc or HO term in a more deterministic context
               | ReasonWeakDetism String Determinism Determinism OptPos
                   -- ^Actual determinism of proc body weaker than declared
               | ReasonPurity String Ident Impurity Impurity OptPos
                   -- ^Calling a proc or HO term or foreign in a more pure context
               | ReasonLooksPure String ProcName Impurity OptPos
                   -- ^Calling a not-pure proc or HO term without ! marker
               | ReasonForeignLanguage String String OptPos
                   -- ^Foreign call with bogus language
               | ReasonForeignArgType String Int OptPos
                   -- ^Foreign call with unknown argument type
               | ReasonForeignArity String Int Int OptPos
                   -- ^Foreign call with wrong arity
               | ReasonBadForeign String String OptPos
                   -- ^Unknown foreign llvm/lpvm instruction
               | ReasonBadMove Exp OptPos
                   -- ^Instruction moves value to a non-variable
               | ReasonResourceDef ProcName ResourceSpec OptPos
                   -- ^Declared resource inconsistent
               | ReasonResourceUndef ProcName Ident OptPos
                   -- ^Output resource not defined in proc body
               | ReasonResourceUnavail ProcName Ident OptPos
                   -- ^Input resource not available in proc call
               | ReasonResourceOutOfScope ProcName ResourceSpec OptPos
                   -- ^Resource not in scope in proc call
               | ReasonUseType ResourceSpec OptPos
                   -- ^Type of resource in use stmt inconsistent with other use
               | ReasonWrongFamily Ident Int TypeFamily OptPos
                   -- ^LLVM instruction expected different argument family
               | ReasonIncompatible Ident TypeRepresentation
                 TypeRepresentation OptPos
                   -- ^Inconsistent arguments to binary LLVM instruction
               | ReasonWrongOutput Ident TypeRepresentation
                 TypeRepresentation OptPos
                   -- ^Wrong output type representation to LLVM instruction
               | ReasonForeignArgRep Ident Int TypeRepresentation
                 String OptPos
                   -- ^Foreign call with wrong argument type
               | ReasonBadCast Ident Ident Int OptPos
                   -- ^Cast operation appearing in non-foreign call argument
               | ReasonBadConstraint Ident Ident Int Exp TypeSpec OptPos
                   -- ^Type constraint on exp is invalid
               | ReasonShouldnt
                   -- ^This error should never happen
               | ReasonActuallyPure String ProcName Impurity OptPos
                   -- ^Calling a pure proc or HO term with unneeded ! marker
            --    | ReasonUndeclaredTerminal ProcName OptPos
            --        -- ^The proc is terminal but not declared so
               | ReasonUnnreachable ProcName OptPos
                   -- ^Statement following a terminal statement
               | ReasonWrongTraitParam ProcName OptPos
                   -- ^Abstract proc with a wrong number of type parameters that
                   -- are bounded to the current trait
               | ReasonNotATrait ProcName OptPos
                   -- ^Abstract proc defined in a non-trait module
               | ReasonTraitImplMissing TraitImplSpec ProcName
                   [TraitImplMismatch] OptPos
                   -- ^Trait implementation lacks a matching concrete proc
               | ReasonMultipleTraitImpl TraitImplSpec ProcName OptPos
                   -- ^Multiple concrete procs exist for a trait implementation
               | ReasonConflictingTraitDefaults TraitImplSpec ProcName OptPos
                   -- ^Several traits' defaults could implement a method
               | ReasonAmbiguousTraitImpl TraitImplSpec [TraitImplSpec] OptPos
                   -- ^Several equally-specific trait implementations apply
               | ReasonTraitPrerequisiteMissing TraitImplSpec TraitImplSpec OptPos
                   -- ^Trait implementation lacks a required prerequisite
               | ReasonTraitPrerequisiteAmbiguous TraitImplSpec TraitImplSpec
                   [TraitImplSpec] OptPos
                   -- ^Trait implementation has an ambiguous prerequisite
               | ReasonConflictingTraitImpls ModSpec TraitImplSpec
                   [(ModSpec, Set ProcSpec)] OptPos
                   -- ^Imported trait implementations resolve to different procs
               deriving (Eq, Ord)


instance Show TypeError where
    show = show . typeErrorMessage


-- |Produce a Message to be stored from a TypeError.
typeErrorMessage :: TypeError -> Message
typeErrorMessage (ReasonMessage msg) = msg
typeErrorMessage (ReasonParam name num pos) =
    Message Error pos $
        "Type/flow error in definition of " ++ showProcName name ++
        ", parameter " ++ show num
typeErrorMessage (ReasonOutputUndef proc param pos) =
    Message Error pos $
        "Output parameter " ++ param ++ " not defined by "
        ++ showProcName proc
typeErrorMessage (ReasonArgType isPartial name num pos) =
    Message Error pos $
        "Type error in " ++
        (if isPartial then "partial application of " else "call to ")
        ++ showProcName name ++ ", argument " ++ show num
typeErrorMessage (ReasonCond pos) =
    Message Error pos
        "Conditional or test expression with non-boolean result"
typeErrorMessage (ReasonArgFlow name num pos) =
    Message Error pos $
        "Uninitialised argument in call to " ++ showProcName name
        ++ ", argument " ++ show num
typeErrorMessage (ReasonUndefinedFlow name pos) =
    Message Error pos $
        "No matching mode in call to " ++ showProcName name
typeErrorMessage (ReasonOverload infos pos) =
    Message Error pos $
        "Ambiguous overloading: call could refer to:" ++
        List.concatMap ("\n    "++) (reverse infos)
typeErrorMessage (ReasonWarnMultipleMatches match rest pos) =
    Message Warning pos $
        "Multiple procedures match this call's types and flows:" ++
        List.concatMap (("\n    "++) . show)
                       (fiProc <$> (match:rest))
        ++ "\nDefaulting to: " ++ show (fiProc match)
typeErrorMessage (ReasonAmbig procName pos varAmbigs) =
    Message Error pos $
        "Type ambiguity in defn of " ++ showProcName procName ++ ":" ++
        concat ["\n    Variable '" ++ v ++ "' could be: " ++
                intercalate ", " (List.map show typs)
                | (v,typs) <- varAmbigs]
typeErrorMessage (ReasonUndef callFrom callTo pos) =
    Message Error pos $
        showProcOrVarName callTo ++ " unknown in " ++ showProcName callFrom
typeErrorMessage (ReasonArity callFrom callTo pos callArity procArity) =
    Message Error pos $
        "Call from " ++ showProcName callFrom
        ++ " to " ++ showProcName callTo ++ " with " ++
        (if callArity == procArity
            then "unsupported argument flow"
            else show callArity ++ " argument(s), expected " ++ show procArity)
typeErrorMessage (ReasonBadReification calledProc pos) =
    Message Error pos $
        "Can't reify call to test " ++ showProcName calledProc ++ " with outputs"
typeErrorMessage (ReasonUndeclared name pos) =
    Message Error pos $
        "Public definition of " ++ showProcName name
        ++ " with some undeclared types."
typeErrorMessage (ReasonUnsatisfiedBound name param tvar bound pos) =
    Message Error pos $
        subject ++ " parameter " ++ param ++ " of " ++ showProcName name
        ++ " does not implement trait " ++ show bound
  where
    subject = case tvar of
        RealTypeVar{} -> "Type variable " ++ show tvar ++ " of"
        FauxTypeVar{} -> "The type of"
typeErrorMessage (ReasonEqual exp1 exp2 pos) =
    Message Error pos $
        "Type of " ++ show exp2 ++ " incompatible with " ++ show exp1
typeErrorMessage (ReasonExpType exp ty pos) =
    Message Error pos $
        "Type of " ++ show exp ++ " incompatible with " ++ show ty
typeErrorMessage (ReasonHigher callFrom callTo pos) =
    Message Error pos $
        "Higher order call to " ++ showProcName callTo ++ " in "
        ++ showProcName callFrom ++ " has a type/flow error."
typeErrorMessage (ReasonHigherFlow callFrom callTo idx flow expected pos) =
    Message Error pos $
        "Higher order call to " ++ showProcName callTo ++ " in "
        ++ showProcName callFrom ++ " has "
        ++ showFlowName flow ++ " flow for argument "
        ++ show idx ++ ", but expects "
        ++ showFlowName expected ++ " flow."
typeErrorMessage (ReasonPartialFlow from to idx flow pos) =
    Message Error pos $
        "Partial application of " ++ showProcName to ++ " in "
        ++ showProcName from ++ " has flow " ++ flowPrefix flow
        ++ " but should be an input."
typeErrorMessage (ReasonDeterminism kind name stmtDetism contextDetism pos) =
    Message Error pos $
        "Calling " ++ determinismFullName stmtDetism ++ " " ++ showProcIdentifier kind name
        ++ " in a " ++ determinismFullName contextDetism ++ " context"
typeErrorMessage (ReasonWeakDetism name actualDetism expectedDetism pos) =
    Message Error pos $
        showProcName name ++ " has " ++ determinismFullName actualDetism
        ++ " determinism, but declared " ++ determinismFullName expectedDetism
typeErrorMessage (ReasonPurity kind name stmtPurity contextPurity pos) =
    Message Error pos $
        "Calling " ++ impurityFullName stmtPurity ++ " "
        ++ showProcIdentifier kind name
        ++ ", expecting at least " ++ impurityFullName contextPurity
typeErrorMessage (ReasonLooksPure kind name impurity pos) =
    Message Error pos $
        "Calling " ++ impurityFullName impurity ++ " " ++ showProcIdentifier kind name
        ++ " without ! non-purity marker"
typeErrorMessage (ReasonForeignLanguage lang instr pos) =
    Message Error pos $
        "Foreign call '" ++ instr ++ "' with unknown language '" ++ lang ++ "'"
typeErrorMessage (ReasonForeignArgType instr argNum pos) =
    Message Error pos $
        "Foreign call '" ++ instr ++ "' with unknown type in argument "
        ++ show argNum
typeErrorMessage (ReasonForeignArity instr actualArity expectedArity pos) =
    Message Error pos $
        "Foreign call '" ++ instr ++ "' with arity " ++ show actualArity
        ++ "; should be " ++ show expectedArity
typeErrorMessage (ReasonBadForeign lang instr pos) =
    Message Error pos $
        "Unknown " ++ lang ++ " instruction '" ++ instr ++ "'"
typeErrorMessage (ReasonBadMove dest pos) =
    Message Error pos $
        "Instruction moves result to non-variable expression " ++ show dest
typeErrorMessage (ReasonResourceDef name res pos) =
    Message Error pos $
        "Type/flow error in definition of " ++ showProcName name ++
        ", resource " ++ show res
typeErrorMessage (ReasonResourceUndef proc res pos) =
    Message Error pos $
        "Output resource " ++ res ++ " not defined by " ++ showProcName proc
typeErrorMessage (ReasonResourceUnavail proc res pos) =
    Message Error pos $
        "Input resource " ++ res ++ " not available at call to "
        ++ showProcName proc
typeErrorMessage (ReasonResourceOutOfScope proc res pos) =
    Message Error pos $
        "Resource " ++ show res ++ " not in scope at call to "
        ++ showProcName proc
typeErrorMessage (ReasonUseType res pos) =
    Message Error pos $
        "Inconsistent type of resource " ++ show res ++ " in use statement"
typeErrorMessage (ReasonWrongFamily instr argNum fam pos) =
    Message Error pos $
        "LLVM instruction '" ++ instr ++ "' argument " ++ show argNum
        ++ ": expected " ++ show fam ++ " argument"
typeErrorMessage (ReasonIncompatible instr rep1 rep2 pos) =
    Message Error pos $
        "LLVM instruction '" ++ instr ++ "' inconsistent arguments "
        ++ show rep1 ++ " and " ++ show rep2
typeErrorMessage (ReasonWrongOutput instr wrongRep rightRep pos) =
    Message Error pos $
        "LLVM instruction '" ++ instr ++ "' wrong output "
        ++ show wrongRep ++ ", should be " ++ show rightRep
typeErrorMessage (ReasonForeignArgRep instr argNum wrongRep rightDesc pos) =
    Message Error pos $
        "LLVM instruction '" ++ instr ++ "' argument " ++ show argNum
        ++ " is " ++ show wrongRep ++ ", should be " ++ rightDesc
typeErrorMessage (ReasonBadCast caller callee argNum pos) =
    Message Error pos $
        "Type cast (:!) in call from " ++ showProcName caller
        ++ " to non-foreign " ++ showProcOrVarName callee
        ++ ", argument " ++ show argNum
typeErrorMessage (ReasonBadConstraint caller callee argNum exp ty pos) =
    Message Error pos $
        "Type constraint " ++ show ty ++ " in call from "
        ++ showProcName caller
        ++ " to " ++ showProcOrVarName callee ++ ", argument " ++ show argNum
        ++ ", is incompatible with expression " ++ show exp
typeErrorMessage ReasonShouldnt =
    Message Error Nothing "Mysterious typing error"
typeErrorMessage (ReasonActuallyPure kind name impurity pos) =
    Message Warning pos $
        "Calling " ++ showProcIdentifier kind name ++ " with unneeded ! marker"
-- XXX These won't work until we better infer terminalness
-- typeErrorMessage (ReasonUndeclaredTerminal name pos) =
--     Message Warning pos $
--         "Proc " ++ name ++ " should be declared terminal"
typeErrorMessage (ReasonUnnreachable name pos) =
    Message Warning pos $
        "In " ++ showProcName name ++ ", this statement is unreachable"
typeErrorMessage (ReasonWrongTraitParam name pos) =
    Message Error pos $
        "In " ++ showProcIdentifier "abstract proc" name
        ++ ", there is not exactly one type parameter that is bounded to the current trait"
typeErrorMessage (ReasonNotATrait name pos) =
    Message Error pos $
        "Abstract procedure " ++ name
        ++ " defined in a non-trait module"
typeErrorMessage (ReasonTraitImplMissing (TraitImplSpec trait typ) name mismatches pos) =
    Message Error pos $
        "Invalid implementation of trait " ++ show trait
        ++ " for type " ++ show typ
        ++ if List.null mismatches
           then ": missing required " ++ showProcName name
           else ": no matching implementation of " ++ showProcName name
                ++ List.concatMap showTraitImplMismatch mismatches
typeErrorMessage (ReasonMultipleTraitImpl (TraitImplSpec trait typ) name pos) =
    Message Error pos $
        "Invalid implementation of trait " ++ show trait
        ++ " for type " ++ show typ
        ++ ": multiple implementations of "
        ++ showProcName name
typeErrorMessage (ReasonConflictingTraitDefaults ispec name pos) =
    Message Error pos $ conflictingTraitDefaults name ispec
typeErrorMessage (ReasonAmbiguousTraitImpl requested candidates pos) =
    Message Error pos $
        "Ambiguous trait implementation for " ++ show requested
        ++ "; most-specific candidates are tied:"
        ++ concatMap (("\n    " ++) . show) candidates
typeErrorMessage (ReasonTraitPrerequisiteMissing implementation required pos) =
    Message Error pos $ "Invalid implementation " ++ show implementation
        ++ ": missing prerequisite implementation " ++ show required
typeErrorMessage (ReasonTraitPrerequisiteAmbiguous implementation required candidates pos) =
    Message Error pos $ "Invalid implementation " ++ show implementation
        ++ ": prerequisite " ++ show required ++ " is ambiguous:"
        ++ concatMap (("\n    " ++) . show) candidates
typeErrorMessage (ReasonConflictingTraitImpls importingMod
                  (TraitImplSpec trait typ) implementations pos) =
    Message Error pos $
        "Module " ++ showModSpec importingMod
        ++ " imports conflicting implementations of trait " ++ show trait
        ++ " for type " ++ show typ ++ ":"
        ++ concatMap showImplementation implementations
        ++ "\nDeclare a local implementation in module "
        ++ showModSpec importingMod ++ " to override the imported implementations"
  where
    showImplementation (mod, procs) =
        "\n    " ++ showModSpec mod ++ " provides {"
        ++ intercalate ", " (show <$> Set.toAscList procs) ++ "}"


-- |Explain why a same-named concrete procedure cannot implement an abstract
-- procedure.  Header differences are detected before ordinary type matching,
-- while the retained type errors cover less direct failures such as bounds.
showTraitImplMismatch :: TraitImplMismatch -> String
showTraitImplMismatch (TraitImplMismatch expected actual errs) =
    "\n    candidate " ++ show actual ++ " does not match:"
    ++ List.concatMap ("\n        " ++) reasons
  where
    differences = traitImplHeaderDifferences expected actual
    fallbackReasons = nub $ messageText . typeErrorMessage <$> errs
    reasons = if List.null differences then fallbackReasons else differences


-- |Describe all directly observable differences between two first-order proc
-- signatures.  Trait implementation matching only supplies FirstInfo values.
traitImplHeaderDifferences :: CallInfo -> CallInfo -> [String]
traitImplHeaderDifferences expected actual =
    concat
        [ difference (fiDetism actual) (fiDetism expected)
            $ "determinism is " ++ determinismFullName (fiDetism actual)
              ++ ", expected " ++ determinismFullName (fiDetism expected)
        , difference (fiImpurity actual) (fiImpurity expected)
            $ "purity is " ++ impurityFullName (fiImpurity actual)
              ++ ", expected " ++ impurityFullName (fiImpurity expected)
        , difference (fiInRes actual, fiOutRes actual)
                     (fiInRes expected, fiOutRes expected)
            $ "resources are " ++ showTraitImplResources actual
              ++ ", expected " ++ showTraitImplResources expected
        , difference (fiNeedsResBang actual) (fiNeedsResBang expected)
            $ "resourcefulness " ++ isIsNot (fiNeedsResBang actual)
              ++ " marked with !, but it " ++ isIsNot (fiNeedsResBang expected)
              ++ " expected"
        , difference (fiPartial actual) (fiPartial expected)
            $ "partial application status differs"
        , if length (fiTypes actual) == length (fiTypes expected)
          then concat $ zipWith3 paramDifferences [1..]
                    (zip (fiTypes actual) (fiFlows actual))
                    (zip (fiTypes expected) (fiFlows expected))
          else ["has " ++ show (length $ fiTypes actual) ++ " parameter(s), expected "
                ++ show (length $ fiTypes expected)]
        ]
  where
    difference actualValue expectedValue msg
        | actualValue == expectedValue = []
        | otherwise = [msg]
    isIsNot True = "is"
    isIsNot False = "is not"
    showTraitImplResources info =
        "inputs {" ++ intercalate ", " (show <$> Set.toList (fiInRes info))
        ++ "}, outputs {"
        ++ intercalate ", " (show <$> Set.toList (fiOutRes info)) ++ "}"
    paramDifferences n (actualType, actualFlow) (expectedType, expectedFlow) =
        difference actualType expectedType
            ("parameter " ++ show n ++ " has type " ++ show actualType
             ++ ", expected " ++ show expectedType)
        ++ difference actualFlow expectedFlow
            ("parameter " ++ show n ++ " has " ++ showFlowName actualFlow
             ++ " flow, expected " ++ showFlowName expectedFlow)


-- | Get the position from a type error
typeErrorPos :: TypeError -> OptPos
typeErrorPos (ReasonMessage (Message _ pos _)) = pos
typeErrorPos (ReasonParam _ _ pos) = pos
typeErrorPos (ReasonOutputUndef _ _ pos) = pos
typeErrorPos (ReasonUndef _ _ pos) = pos
typeErrorPos (ReasonArgType _ _ _ pos) = pos
typeErrorPos (ReasonCond pos) = pos
typeErrorPos (ReasonArgFlow _ _ pos) = pos
typeErrorPos (ReasonUndefinedFlow _ pos) = pos
typeErrorPos (ReasonOverload _ pos) = pos
typeErrorPos (ReasonWarnMultipleMatches _ _ pos) = pos
typeErrorPos (ReasonAmbig _ pos _) = pos
typeErrorPos (ReasonArity _ _ pos _ _) = pos
typeErrorPos (ReasonBadReification _ pos) = pos
typeErrorPos (ReasonUndeclared _ pos) = pos
typeErrorPos (ReasonUnsatisfiedBound _ _ _ _ pos) = pos
typeErrorPos (ReasonEqual _ _ pos) = pos
typeErrorPos (ReasonExpType _ _ pos) = pos
typeErrorPos (ReasonHigher _ _ pos) = pos
typeErrorPos (ReasonHigherFlow _ _ _ _ _ pos) = pos
typeErrorPos (ReasonPartialFlow _ _ _ _ pos) = pos
typeErrorPos (ReasonDeterminism _ _ _ _ pos) = pos
typeErrorPos (ReasonWeakDetism _ _ _ pos) = pos
typeErrorPos (ReasonPurity _ _ _ _ pos) = pos
typeErrorPos (ReasonLooksPure _ _ _ pos) = pos
typeErrorPos (ReasonForeignLanguage _ _ pos) = pos
typeErrorPos (ReasonForeignArgType _ _ pos) = pos
typeErrorPos (ReasonForeignArity _ _ _ pos) = pos
typeErrorPos (ReasonBadForeign _ _ pos) = pos
typeErrorPos (ReasonBadMove _ pos) = pos
typeErrorPos (ReasonResourceDef _ _ pos) = pos
typeErrorPos (ReasonResourceUndef _ _ pos) = pos
typeErrorPos (ReasonResourceUnavail _ _ pos) = pos
typeErrorPos (ReasonResourceOutOfScope _ _ pos) = pos
typeErrorPos (ReasonUseType _ pos) = pos
typeErrorPos (ReasonWrongFamily _ _ _ pos) = pos
typeErrorPos (ReasonIncompatible _ _ _ pos) = pos
typeErrorPos (ReasonWrongOutput _ _ _ pos) = pos
typeErrorPos (ReasonForeignArgRep _ _ _ _ pos) = pos
typeErrorPos (ReasonBadCast _ _ _ pos) = pos
typeErrorPos (ReasonBadConstraint _ _ _ _ _ pos) = pos
typeErrorPos ReasonShouldnt = Nothing
typeErrorPos (ReasonActuallyPure _ _ _ pos) = pos
typeErrorPos (ReasonUnnreachable _ pos) = pos
typeErrorPos (ReasonWrongTraitParam _ pos) = pos
typeErrorPos (ReasonNotATrait _ pos) = pos
typeErrorPos (ReasonTraitImplMissing _ _ _ pos) = pos
typeErrorPos (ReasonMultipleTraitImpl _ _ pos) = pos
typeErrorPos (ReasonConflictingTraitDefaults _ _ pos) = pos
typeErrorPos (ReasonAmbiguousTraitImpl _ _ pos) = pos
typeErrorPos (ReasonTraitPrerequisiteMissing _ _ pos) = pos
typeErrorPos (ReasonTraitPrerequisiteAmbiguous _ _ _ pos) = pos
typeErrorPos (ReasonConflictingTraitImpls _ _ _ pos) = pos


----------------------------------------------------------------
--                       The Typed Monad
----------------------------------------------------------------

-- |The Typed monad is a state transformer monad carrying the
--  typing state over the compiler monad.
type Typed = StateT Typing Compiler


-- | A variable type assignment (symbol table), with a list of type errors. Also
--   records bindings of type variables, and contains a counter for generating
--   new type variables.
data Typing = Typing {
                  tyProcDef::ProcDef                 -- ^proc definition being checked
                , typingDict::VarDict                -- ^variable types
                , tvarDict::TypeVarDict              -- ^type variable bindings and bounds
                , typeVarCounter::Int                -- ^for renumbering tvars
                , typingErrs::[TypeError]            -- ^type errors seen
                , tyTmpCtr::Int                      -- ^temp variable counter
                , tyDeterminism::Determinism         -- ^current detism context
                , tyProcName::ProcName               -- ^proc being checked
                , tyModule::ModSpec                  -- ^module of checked proc
                , tyPos::OptPos                      -- ^src position of procdef
                } deriving Eq


instance Show Typing where
  show (Typing _ dict tvardict _ errs _ detism _ _ _) =
    "Typing " ++ showVarMap dict
    ++ " in " ++ show detism ++ " context; "
    ++ showVarMap (Map.mapKeys show tvardict)
    ++ if List.null errs
       then " (with no errors)"
       else " with errors: " ++ show errs


-- |Find the definition of the specified type visible from the current module.
-- TypeErrors are reported in the case the lookup reports an error
lookupTyped :: String -> OptPos -> TypeSpec -> Typed TypeSpec
lookupTyped context pos ty = do
    (msgs, ty') <- lift $ lookupType' context pos ty
    mapM_ (typeError . ReasonMessage) msgs
    ultimateType ty'


-- |Follow type variables to fully recursively resolve a type.
ultimateType  :: TypeSpec -> Typed TypeSpec
ultimateType ty@TypeVariable{typeVariableName=tvar, typeVariableBounds=bounds} = do
    addTypeVarBounds tvar bounds
    binding <- gets $ Map.lookup tvar . tvarDict
    logTyped $ "Type variable " ++ show tvar ++ " has binding " ++ show binding
    case binding of
        Just (Left ty') -> ultimateType ty'
        _               -> return ty
ultimateType (TypeSpec mod name args) =
    TypeSpec mod name <$> mapM ultimateType args
ultimateType ty@HigherOrderType{higherTypeParams=typeFlows} = do
    types <- mapM (ultimateType . typeFlowType) typeFlows
    return ty{higherTypeParams=zipWith TypeFlow types (typeFlowMode <$> typeFlows)}
ultimateType ty = return ty


-- |Bind all type variables in chain to specified type.  Make sure we don't bind
-- a type variable to itself.
bindTypeVariables :: TypeSpec -> TypeSpec -> Typed ()
bindTypeVariables ty1@TypeVariable{typeVariableName=name1} ty2@TypeVariable{typeVariableName=name2} =
    unless (name1 == name2) $ do
        nxt <- gets (concreteTypeBinding <=< (Map.lookup name1 . tvarDict))
        modify $ \t -> t { tvarDict = Map.insert name1 (Left ty2) $ tvarDict t }
        when (isJust nxt) $ bindTypeVariables (fromJust nxt) ty2
bindTypeVariables ty1@TypeVariable{typeVariableName=var} ty2 = do
    nxt <- gets (concreteTypeBinding <=< (Map.lookup var . tvarDict))
    modify $ \t -> t { tvarDict = Map.insert var (Left ty2) $ tvarDict t }
    when (isJust nxt) $ bindTypeVariables (fromJust nxt) ty2
bindTypeVariables _ _ = return ()


concreteTypeBinding :: Either TypeSpec (Set TraitSpec) -> Maybe TypeSpec
concreteTypeBinding (Left ty) = Just ty
concreteTypeBinding Right{}   = Nothing


-- |Record a trait constraint for a type variable without replacing its other
-- constraints.  Once a variable has been bound to a concrete type, that
-- binding remains authoritative.
addTypeVarBounds :: TypeVarName -> Set TraitSpec -> Typed ()
addTypeVarBounds _ bounds | Set.null bounds = return ()
addTypeVarBounds name bounds =
    modify $ \typing -> typing { tvarDict =
        Map.alter addBound name (tvarDict typing) }
  where
    addBound Nothing              = Just $ Right bounds
    addBound old@(Just Left{})    = old
    addBound (Just (Right oldBounds)) = Just $ Right $ oldBounds `Set.union` bounds


typeVarBounds :: TypeSpec -> Typed (Set TraitSpec)
typeVarBounds ty = gets $ flip typeVarBoundsIn ty . tvarDict


-- |Return the bounds stated directly on an occurrence of a type variable,
-- together with bounds recorded directly for that variable.  This deliberately
-- does not follow a type-variable binding; callers that need the constraints
-- of the resolved variable should use 'effectiveTypeVarBoundsIn'.
typeVarBoundsIn :: TypeVarDict -> TypeSpec -> Set TraitSpec
typeVarBoundsIn dict TypeVariable{typeVariableName=name, typeVariableBounds=bounds}
    = bounds `Set.union`
        case Map.lookup name dict of
            Just (Right bounds') -> bounds'
            _                   -> Set.empty
typeVarBoundsIn _ _ = Set.empty


-- |Return all trait bounds known for a type variable, following bindings in
-- the dictionary.  Matching can bind a candidate variable to another variable
-- using a @Left@ entry, so a direct lookup can otherwise incorrectly make a
-- bounded candidate appear unbounded.  The visited set also makes malformed
-- cyclic bindings harmless.
effectiveTypeVarBoundsIn :: TypeVarDict -> TypeSpec -> Set TraitSpec
effectiveTypeVarBoundsIn dict = go Set.empty
  where
    go seen ty@TypeVariable{typeVariableName=name,typeVariableBounds=bounds}
        | name `Set.member` seen = bounds
        | otherwise = bounds `Set.union` case Map.lookup name dict of
            Just (Left ty')      -> go (Set.insert name seen) ty'
            Just (Right bounds') -> bounds'
            Nothing              -> Set.empty
    go _ _ = Set.empty


-- |The empty typing, assigning every var the type AnyType.
initTyping :: ProcDef -> ModSpec -> Typing
initTyping def mod = Typing def Map.empty Map.empty (procFauxTypeVarCount def) []
    (shouldnt "unititialised counter") (procDetism def) (procName def) mod
    (procPos def)


-- |Generate and return a new temp variable name
genSym :: Typed VarName
genSym = do
    tmpCount <- gets tyTmpCtr
    modify $ \s -> s{tyTmpCtr = tmpCount + 1}
    return $ mkTempName tmpCount


-- | Generate statements to save and restore the specified variable to/from a
-- temporary variable, recording the type of the new temp variable.  The
-- specified variable must already be typed.
saveRestore :: VarName -> Typed (Placed Stmt, Placed Stmt)
saveRestore var = do
    ty <- ultimateVarType var
    tmpVar <- genSym
    setVarType tmpVar ty
    let save = move (varGetTyped var ty) (varSetTyped tmpVar ty)
    let restore = move (varGetTyped tmpVar ty) (varSetTyped var ty)
    return (save,restore)


-- | Apply the monadic action with the given temp counter, returning the 
-- action's value and the new tempt counter
withCounter :: Int -> Typed m -> Typed (m, Int)
withCounter tmpCtr action = do
    oldTmpCtr <- gets tyTmpCtr
    modify $ \s -> s{tyTmpCtr=tmpCtr}
    m <- action
    tmpCtr' <- gets tyTmpCtr
    modify $ \s -> s{tyTmpCtr=oldTmpCtr}
    return (m, tmpCtr')


-- | Apply the monadic action with the specified determinism, leaving the
-- determinism as it was.
withDeterminism :: Determinism -> Moded m -> Moded m
withDeterminism detism action = do
    origDetism <- getsTy tyDeterminism
    lift $ modify $ \s -> s{tyDeterminism = detism}
    m <- action
    lift $ modify $ \s -> s{tyDeterminism = origDetism}
    return m


-- |Does the current typing have no errors?
validTyping :: Typed Bool
validTyping = gets $ List.null . typingErrs


-- |Get the ultimate type of variable.  If the type of the variable is
-- completely unknown, a type variable will be assigned, so this will never
-- return AnyType as a type.  It will also follow type variable bindings to get
-- the ultimate type of the variable.
ultimateVarType :: VarName -> Typed TypeSpec
ultimateVarType var = do
    ty <- varType var >>= ultimateType
    case ty of
        AnyType -> do
            ty' <- freshTypeVar
            setVarType var ty'
            return ty'
        _ -> return ty


-- |Get the type associated with a variable; AnyType if no constraint has
--  been imposed on that variable.  Does not follow type variable chains.
varType :: VarName -> Typed TypeSpec
varType var = gets $ Map.findWithDefault AnyType var . typingDict


-- |Set the type associated with a variable; does not check that the type is
-- consistent.
setVarType :: VarName -> TypeSpec -> Typed ()
setVarType var ty =
    modify (\t -> t { typingDict=Map.insert var ty $ typingDict t } )


-- |Constrain the type of the specified variable to be a subtype of the
--  specified type.  If this produces an invalid type, the specified type
--  error describes the error.
constrainVarType :: TypeError -> VarName -> TypeSpec -> Typed ()
constrainVarType reason var ty = do
    ty' <- varType var
    ty'' <- unifyTypes reason ty ty'
    logTyped $ "Variable " ++ var ++ " type constrained to " ++ show ty''
    setVarType var ty''


constrainType :: TypeError -> (TypeRepresentation -> Bool) -> TypeSpec -> Typed ()
constrainType reason constraint ty = do
    ty' <- lookupTyped "type constraint" (typeErrorPos reason) ty
    typeRep <- trustFromJust "constrainType"
           <$> lift (lookupTypeRepresentation ty')
    reportErrorUnless reason (constraint typeRep)


-- |Unify two types, returning a type that describes all instances of both input
-- types.  If this produces an invalid type, the specified type error describes
-- the error.  Unifying types may have the effect of binding variables.
unifyTypes :: TypeError -> TypeSpec -> TypeSpec -> Typed TypeSpec
unifyTypes reason t1 t2 = do
    let pos = typeErrorPos reason
    t1' <- lookupTyped "unification" pos t1
    t2' <- lookupTyped "unification" pos t2
    logTyped $ "Unifying types " ++ show t1 ++ " (-> " ++ show t1'
               ++ ") and " ++ show t2 ++ " (-> " ++ show t2' ++ ")"
    t <- unifyTypes' reason t1' t2'
    logTyped $ "  Unification yields " ++ show t
    bindTypeVariables t1 t
    bindTypeVariables t2 t
    return t


-- | Find the type that matches both specified type specs.  If there is no such
-- type, report the specified type error and return InvalidType.  If either or
-- both arguments are type variables, this need not bind them, as unifyTypes
-- will do that.
unifyTypes' :: TypeError -> TypeSpec -> TypeSpec -> Typed TypeSpec
unifyTypes' reason ty1 ty2
  | occursCheck ty1 ty2 = invalidTypeError reason
unifyTypes' reason InvalidType _ = return InvalidType
unifyTypes' reason _ InvalidType = return InvalidType
unifyTypes' reason AnyType ty    = return ty
unifyTypes' reason ty AnyType    = return ty
unifyTypes' reason ty1@TypeVariable{typeVariableName=name1}
                   ty2@TypeVariable{typeVariableName=name2}
    | name1 == name2 = do
        mergeTypeVarBounds name1 ty1 ty2
        return ty1
unifyTypes' reason ty1@(TypeVariable RealTypeVar{} _) ty2@(TypeVariable RealTypeVar{} _)
    = invalidTypeError reason
unifyTypes' _ ty1@TypeVariable{} ty2@TypeVariable{} = do
    let result = min ty1 ty2
    mergeTypeVarBounds (typeVariableName result) ty1 ty2
    return result
unifyTypes' reason TypeVariable{typeVariableName=RealTypeVar{}} _ =
    invalidTypeError reason
unifyTypes' reason var@TypeVariable{typeVariableName=FauxTypeVar{}} ty = do
    bounds <- typeVarBounds var
    if Set.null bounds
        then return ty
        else unifyTypeVarBounds reason bounds ty
unifyTypes' reason ty var@(TypeVariable RealTypeVar{} _) = unifyTypes' reason var ty
unifyTypes' reason ty var@(TypeVariable FauxTypeVar{} _) = unifyTypes' reason var ty
unifyTypes' reason ty1@Representation{} ty2@Representation{}
    | ty1 == ty2 = return ty1
    | otherwise  = invalidTypeError reason
unifyTypes' reason ty1@(Representation rep1) ty2@TypeSpec{} = do
    rep2 <- lift $ lookupTypeRepresentation ty2
    if Just rep1 == rep2
    then return ty2
    else invalidTypeError reason
unifyTypes' reason ty1@TypeSpec{} ty2@(Representation rep2) = do
    rep1 <- lift $ lookupTypeRepresentation ty1
    if rep1 == Just rep2
    then return ty1
    else invalidTypeError reason
unifyTypes' reason ty1@(TypeSpec m1 n1 ps1) ty2@(TypeSpec m2 n2 ps2)
    | n1 == n2 && modsMatch && sameLength ps1 ps2 =
        TypeSpec m n1 <$> zipWithM (unifyTypes reason) ps1 ps2
    | otherwise = invalidTypeError reason
  where (modsMatch, m)
          | m1 `isSuffixOf` m2 = (True,  m2)
          | m2 `isSuffixOf` m1 = (True,  m1)
          | otherwise          = (False, [])
unifyTypes' reason (HigherOrderType mods1 ps1) (HigherOrderType mods2 ps2)
    | sameLength ps1Tys ps2Tys
            && mods1' == mods2'
            && and (zipWith (==) ps1Fls ps2Fls) = do
        logTyped $ "Unifying higher types " ++ show ps1Tys ++ "; " ++ show ps2Tys
        HigherOrderType mods1' . zipWith (flip TypeFlow) ps1Fls <$>
            zipWithM (unifyTypes reason) ps1Tys ps2Tys
    | otherwise =
        typeError reason >> return InvalidType
    where
        (mods1', (ps1Tys, ps1Fls)) = typeFlowsToSemiDet mods1 ps1 ps2
        (mods2', (ps2Tys, ps2Fls)) = typeFlowsToSemiDet mods2 ps2 ps1
unifyTypes' reason _ _ = typeError reason >> return InvalidType


-- |Merge the trait bounds carried by two occurrences of one type variable.
-- The occurrences may each mention a different trait; the variable must meet
-- all of them.
mergeTypeVarBounds :: TypeVarName -> TypeSpec -> TypeSpec -> Typed ()
mergeTypeVarBounds name ty1 ty2 = do
    bounds1 <- typeVarBounds ty1
    bounds2 <- typeVarBounds ty2
    let bounds = bounds1 `Set.union` bounds2
    unless (Set.null bounds) $
        modify $ \typing -> typing { tvarDict =
            Map.insert name (Right bounds) (tvarDict typing) }


unifyTypeVarBounds :: TypeError -> Set TraitSpec -> TypeSpec -> Typed TypeSpec
unifyTypeVarBounds reason bounds ty = do
    knownTraitImpls <- lift $ getModuleImplementationField modKnownTraitImpls
    let resolve bound = do
            let requested = TraitImplSpec bound ty
            case resolveTraitImpl requested knownTraitImpls of
                TraitImplNotFound ->
                    typeError reason >> return Nothing
                TraitImplAmbiguous ambiguousReq candidates ->
                    typeError (ReasonAmbiguousTraitImpl ambiguousReq candidates $
                        typeErrorPos reason) >> return Nothing
                TraitImplResolved declared _ ->
                    return $ (bound,) <$> specialiseTraitImpl declared ty
    resolved <- mapM resolve $ Set.toList bounds
    case sequence resolved of
        Nothing -> return InvalidType
        Just implementations -> do
            forM_ implementations $ \(bound, specialised) -> do
                void $ unifyTypes reason ty $ implType specialised
                void $ unifyTypes reason bound $ implTrait specialised
            return ty

invalidTypeError :: TypeError -> Typed TypeSpec
invalidTypeError reason = typeError reason >> return InvalidType


-- | Checks if two types' are cyclic.
-- That is if one type variable is contained in the other
occursCheck :: TypeSpec -> TypeSpec -> Bool
occursCheck TypeVariable{} TypeVariable{} = False
occursCheck ty1@TypeVariable{typeVariableName=nm} ty2
  = containsTypeVar nm ty2
occursCheck ty1 ty2@TypeVariable{typeVariableName=nm}
  = containsTypeVar nm ty1
occursCheck _ _ = False


-- | Checks if the given TypeVarName is contained within the TypeSpec.
-- Does not hold for a TypeVariable
containsTypeVar :: TypeVarName -> TypeSpec -> Bool
containsTypeVar nm TypeVariable{typeVariableName=nm'} = nm == nm'
containsTypeVar nm TypeSpec{typeParams=tys} = any (containsTypeVar nm) tys
containsTypeVar nm HigherOrderType{higherTypeParams=params}
  = any (containsTypeVar nm . typeFlowType) params
containsTypeVar _ _ = False


-- |Generate a unique fresh type variable.
freshTypeVar :: Typed TypeSpec
freshTypeVar = do
    next <- gets typeVarCounter
    modify $ \st -> st { typeVarCounter = next+1 }
    return $ TypeVariable (FauxTypeVar next) Set.empty


-- |Record a type error in the current typing.
typeError :: TypeError -> Typed ()
typeError = typeErrors . (:[])


-- |Record a list of type errors in the current typing.
typeErrors :: [TypeError] -> Typed ()
typeErrors errs = do
    unless (List.null errs) $ logTyped $ "Recording error(s): " ++ show errs
    modify $ \t -> t { typingErrs=errs ++ typingErrs t }


localBodyProcs :: ProcImpln -> Set RoughProcSpec
localBodyProcs (ProcDefSrc body) =
    foldStmts localCalls (const . const) Set.empty body
localBodyProcs ProcDefPrim{} =
    shouldnt "Type checking compiled code"

localCalls :: Set RoughProcSpec -> Stmt -> OptPos -> Set RoughProcSpec
localCalls idents (ProcCall (First m name _) _ _ _) _
  = Set.insert (RoughProc m name) idents
localCalls idents _ _ = idents


-- |Return the ultimate type of an expression.
expType :: Placed Exp -> Typed TypeSpec
expType expr = do
    logTyped $ "Finding type of expr " ++ show expr
    ty <- placedApply expType' expr
    logTyped $ "  Type = " ++ show ty
    return ty


expType' :: Exp -> OptPos -> Typed TypeSpec
expType' IntValue{} _          = return $ TypeSpec ["wybe"] "int" []
expType' FloatValue{} _        = return $ TypeSpec ["wybe"] "float" []
expType' CharValue{} _         = return $ TypeSpec ["wybe"] "char" []
expType' StringValue{} _       = return stringType
expType' expr@ConstStruct{} _  = return AnyType -- will be explicitly typed
expType' (AnonProc mods params pstmts _ _) pos = do
    mapM_ ultimateVarType $ paramName <$> params
    params' <- updateParamTypes $ (`maybePlace` pos) <$> params
    return $ HigherOrderType mods $ paramTypeFlow . content <$> params'
expType' (Closure pspec closed) _ = do
    ProcDef _ (ProcProto _ params res) _ _ _ _ _ _ _ detism _ impurity _ _ _ _ _ _
        <- lift $ getProcDef pspec
    let params' = List.filter ((==Ordinary) . paramFlowType . content) params
    let typeFlows = paramTypeFlow . content <$> params'
    let pTypes = typeFlowType <$> typeFlows
    let pFlows = typeFlowMode <$> typeFlows
    let nClosed = length closed
    let (closedFlows, freeFlows) = List.splitAt nClosed pFlows
    if nClosed <= length params' && replicate nClosed ParamIn == closedFlows
    then do
        pTypes' <- refreshTypes Map.empty pTypes
        closedTypes <- mapM expType closed
        zipWithM_ (unifyTypes ReasonShouldnt) pTypes' closedTypes
        freeTypes <- mapM ultimateType (List.drop nClosed pTypes')
        let resful = not $ List.null res
        return $ HigherOrderType
                    (normaliseModifiers
                        $ ProcModifiers detism MayInline
                            impurity RegularProc resful)
                    $ zipWith TypeFlow freeTypes freeFlows
    else do
        typeError ReasonShouldnt
        return InvalidType
expType' FailExpr _                   = return AnyType
expType' (Var name _ _) _             = ultimateVarType name
expType' (Typed _ typ _) pos          =
    lookupTyped "typed expression" pos typ
expType' expr _ =
    shouldnt $ "Expression '" ++ show expr ++ "' left after flattening"


-- |Works out the declared flow direction of an actual parameter, paired
-- with whether or not the actual value is in fact available (is a constant
-- or a previously assigned variable), and with whether the call this arg
-- appears in should be delayed until this argument variable is assigned.
expMode :: Placed Exp -> Moded (FlowDirection,Bool,Maybe VarName)
expMode = expMode' . content

expMode' :: Exp -> Moded (FlowDirection,Bool,Maybe VarName)
expMode' IntValue{}    = return (ParamIn, True, Nothing)
expMode' FloatValue{}  = return (ParamIn, True, Nothing)
expMode' StringValue{} = return (ParamIn, True, Nothing)
expMode' ConstStruct{} = return (ParamIn, True, Nothing)
expMode' CharValue{}   = return (ParamIn, True, Nothing)
expMode' Closure{}     = return (ParamIn, True, Nothing)
expMode' AnonProc{}    = return (ParamIn, True, Nothing)
expMode' (Var name flow _) = do
    assigned <- get
    return (flow, name `assignedIn` assigned, Nothing)
expMode' FailExpr      = return (ParamIn, True, Nothing)
expMode' (Typed expr _ _) = expMode' expr
expMode' expr =
    shouldnt $ "Expression '" ++ show expr ++ "' left after flattening"


-- | Transform gievn ProcModifiers and TypeFlows to SemiDet, transforming a
-- Det modified list of TypeFlows ending in an out flowing boolean typed into
-- SemiDet
typeFlowsToSemiDet :: ProcModifiers -> [TypeFlow] -> [TypeFlow]
                   -> (ProcModifiers, ([TypeSpec], [FlowDirection]))
typeFlowsToSemiDet mods@ProcModifiers{modifierDetism=Det} tfs@(_:_) others
    | test == TypeFlow boolType ParamOut
      && sameLength others semiTFs = (normaliseModifiers mods{modifierDetism=SemiDet},
                                      unzipTypeFlows semiTFs)
  where
    semiTFs = init tfs
    test = last tfs
typeFlowsToSemiDet mods tfs _ = (normaliseModifiers mods, unzipTypeFlows tfs)

normaliseModifiers :: ProcModifiers -> ProcModifiers
normaliseModifiers mods@ProcModifiers{modifierImpurity=imp}
    = mods{modifierInline=MayInline,
           modifierImpurity=max imp Pure,
           modifierVariant=RegularProc}


----------------------------------------------------------------
--                  Type Checking Trait Impls
----------------------------------------------------------------

-- |Check locally-defined trait impls and store their resolved vtable procs
typecheckLocalTraitImpls :: ModSpec -> Compiler [TypeError]
typecheckLocalTraitImpls thisMod = do
    reenterModule thisMod
    logMsg Types "Checking local trait impls:"
    traitImpls <- getModuleImplementationField modKnownTraitImpls
    traitImplProcs <- mapM (uncurry typecheckLocalTraitImpl)
            $ Map.toList $ Map.filter (isNothing . traitImplMod) traitImpls
    logMsg Types $ "Local trait impls: " ++ show traitImplProcs
    updateModImplementation $ \imp -> imp { modTraitImplProcs = Map.fromList $ catOKs traitImplProcs }
    reexitModule
    return $ concatMap errList traitImplProcs


-- |Check that all independently imported implementations of each trait/type
-- pair resolve to the same concrete procedures. 
checkImportedTraitImpls :: ModSpec -> Compiler [TypeError]
checkImportedTraitImpls [] = return []
checkImportedTraitImpls thisMod = do
    reenterModule thisMod
    impl <- getModuleImplementationField id
    directOwners <- importedTraitImplOwners $ Map.keys $ modImports impl
    inheritedOwners <- maybe (return Map.empty) inheritedTraitImplOwners
        $ modNestedIn impl
    let owners = Map.unionWith Set.union directOwners inheritedOwners
        localSpecs = Map.keysSet
            $ Map.filter (isNothing . traitImplMod) $ modKnownTraitImpls impl
        importedOnly = Map.withoutKeys owners localSpecs
    errs <- concat <$> mapM (uncurry (checkImportedTraitImpl thisMod))
        (Map.toAscList importedOnly)
    reexitModule
    return errs


-- |Collect the original defining modules advertised by direct imports.
importedTraitImplOwners :: [ModSpec]
                        -> Compiler (Map TraitImplSpec (Set ModSpec))
importedTraitImplOwners mods = Map.unionsWith Set.union <$> mapM owners mods
  where
    owners mod = do
        iface <- modInterface . trustFromJust "importedTraitImplOwners"
            <$> getLoadingModule mod
        return $ Map.map Set.singleton $ traitImpls iface


-- |A nested module inherits the effective implementations visible in its
-- parent.  Convert a parent-local marker back to the parent's module spec.
inheritedTraitImplOwners :: ModSpec
                         -> Compiler (Map TraitImplSpec (Set ModSpec))
inheritedTraitImplOwners parent = do
    impl <- getLoadedModuleImpln parent
    return $ Map.map (Set.singleton . fromMaybe parent . traitImplMod)
        $ modKnownTraitImpls impl


-- |Compare the resolved procedure sets for all owners of one imported impl.
checkImportedTraitImpl :: ModSpec -> TraitImplSpec -> Set ModSpec
                       -> Compiler [TypeError]
checkImportedTraitImpl thisMod ispec owners
  | Set.size owners < 2 = return []
  | otherwise = do
        implementations <- mapM implementation $ Set.toAscList owners
        return $ case sequence implementations of
            Nothing -> []
            Just impls@((_, firstProcs):rest)
                | all ((== firstProcs) . snd) rest -> []
                | otherwise ->
                    [ReasonConflictingTraitImpls
                        thisMod ispec impls Nothing]
            Just [] -> shouldnt "checkImportedTraitImpl: no implementation owners"
  where
    implementation owner = do
        procs <- Map.lookup ispec . modTraitImplProcs
            <$> getLoadedModuleImpln owner
        return $ (owner,) . Set.fromList <$> procs


typecheckLocalTraitImpl :: TraitImplSpec -> KnownTraitImpl
                        -> Compiler (MaybeErr (TraitImplSpec, [ProcSpec]))
typecheckLocalTraitImpl ispec@(TraitImplSpec trait _) traitImpl = do
    let traitMod = trustFromJust "typecheckLocalTraitImpl" (typeModule trait)
    let pos = traitImplPos traitImpl
    absProcs <- abstractProcs trait
    matched <- mapM (uncurry (typecheckTraitImplProc pos ispec)) absProcs
    prerequisites <- allTraitPrerequisites trait
    known <- getModuleImplementationField modKnownTraitImpls
    let prerequisiteErrors = concatMap (checkPrerequisite known) prerequisites
        checkPrerequisite implementations prerequisite =
            let required = TraitImplSpec prerequisite (implType ispec)
            in case resolveTraitImpl required implementations of
                TraitImplNotFound -> [ReasonTraitPrerequisiteMissing ispec required pos]
                TraitImplAmbiguous req candidates ->
                    [ReasonTraitPrerequisiteAmbiguous ispec req candidates pos]
                TraitImplResolved{} -> []
        errs = prerequisiteErrors ++ concatMap errList matched
    return $ if List.null errs
        then OK (ispec, catOKs matched)
        else Err errs


typecheckTraitImplProc :: OptPos -> TraitImplSpec -> ProcSpec -> ProcDef -> Compiler (MaybeErr ProcSpec)
typecheckTraitImplProc pos ispec absProcSpec absProcDef = do
    thisMod <- getModuleSpec
    knownProcs <- getModuleImplementationField modKnownProcs
    let name = procName absProcDef
        procSpecs = Set.toList $ Map.findWithDefault Set.empty name knownProcs
    concrete <- filterM (fmap (isNothing . procAbstract) . getProcDef) procSpecs
    concreteDefs <- mapM getProcDef concrete
    let visible = preferExplicitTraitImpl $ zip concrete concreteDefs
    results <- mapM (matchTraitImplProc ispec absProcSpec absProcDef . fst) visible
    let (mismatches, matches) = partitionEithers results
    let preferredMatches = List.filter ((== thisMod) . procSpecMod) matches
        matches' = if List.null preferredMatches then matches else preferredMatches
        -- One default can implement several traits' methods, but if several
        -- could, only an explicit procedure can say which is meant.
        matchedDefaults = [spec | (spec, def) <- visible,
            spec `elem` matches, isInstantiatedDefaultProc def]
    return $ case matches' of
        _ | length matchedDefaults > 1 ->
            Err [ReasonConflictingTraitDefaults ispec name pos]
        [match] -> OK match
        []      -> Err [ReasonTraitImplMissing ispec name mismatches pos]
        _       -> Err [ReasonMultipleTraitImpl ispec name pos]


matchTraitImplProc :: TraitImplSpec -> ProcSpec -> ProcDef -> ProcSpec
                     -> Compiler (Either TraitImplMismatch ProcSpec)
matchTraitImplProc ispec@(TraitImplSpec trait _) absProcSpec absProcDef implProcSpec = do
    implProcDef <- getProcDef implProcSpec
    let traitMod = trustFromJust "typecheckLocalTraitImpl" (typeModule trait)
    absProto <- traitImplProcProto ispec absProcDef
    let absProcDef' = absProcDef { procProto = absProto }
    ((absInfo, displayImplInfo, result), _) <- runStateT
        (matchTraitImplProc' absProcSpec absProcDef' implProcSpec implProcDef)
        $ initTyping absProcDef'{procAnnotatedParams = Set.empty} traitMod

    return $ case result of
        OK _ -> Right implProcSpec
        Err errs -> Left $ TraitImplMismatch absInfo displayImplInfo errs


matchTraitImplProc' :: ProcSpec -> ProcDef -> ProcSpec -> ProcDef
                    -> Typed (CallInfo, CallInfo,
                              MaybeErr (CallInfo, Typing))
matchTraitImplProc' absProcSpec absProcDef implProcSpec implProcDef = do
    absInfo <- firstInfo absProcDef absProcSpec
    implInfo <- firstInfo implProcDef implProcSpec
    let displayImplInfo = callInfoWithDeclaredTypes implProcDef implInfo
    let absInfo' = fromMaybe absInfo $ boolFnToTest absInfo
        implInfo' = fromMaybe implInfo $ boolFnToTest implInfo
        displayImplInfo' = fromMaybe displayImplInfo
            $ boolFnToTest displayImplInfo
    let pos = procPos absProcDef
        hasBang = fiNeedsResBang absInfo
    typesMatch <- matchTraitImplTypes
        absProcDef implProcDef absInfo' implInfo'
    result <- if matchTraitImplHeaders absInfo' implInfo'
                    && typesMatch
        then matchTypes (procName absProcDef) (procName implProcDef) pos hasBang
            (fiTypes absInfo) (fiFlows absInfo) implInfo
        else do
            logTyped $ "proc headers mismatched: \n" ++ show absInfo ++ "\n" ++ show implInfo
            return $ Err []
    return (absInfo', displayImplInfo', result)


-- |Restore a procedure's declared types for diagnostics.
callInfoWithDeclaredTypes :: ProcDef -> CallInfo -> CallInfo
callInfoWithDeclaredTypes def info@FirstInfo{} = do
    let params = content <$> procProtoParams (procProto def)
        types = paramType <$> List.filter ((== Ordinary) . paramFlowType) params
    info { fiTypes = types, fiMatchedTypes = types }
callInfoWithDeclaredTypes _ info = info


-- |A concrete procedure implementing a trait method must have the expected
-- types, modulo renaming its type variables.
matchTraitImplTypes :: ProcDef -> ProcDef -> CallInfo -> CallInfo -> Typed Bool
matchTraitImplTypes expectedDef actualDef expected actual = do
    bounds <- gets tvarDict
    let canonicalTypes info =
            let ((types, _), _) = canonicalise 0 bounds $ fiTypes info
            in types
        typesMatch
            | genericParams expectedDef || genericParams actualDef =
                canonicalParams expectedDef == canonicalParams actualDef
            | otherwise = canonicalTypes expected == canonicalTypes actual
    return typesMatch
  where
    paramTypes = (paramType . content <$>) . procProtoParams . procProto
    genericParams = any genericType . paramTypes
    canonicalParams def = fst $ canonicalise 0 Map.empty $ paramTypes def


matchTraitImplHeaders :: CallInfo -> CallInfo -> Bool
matchTraitImplHeaders absInfo implInfo =
    fiDetism absInfo == fiDetism implInfo
    && fiImpurity absInfo == fiImpurity implInfo
    && fiFlows absInfo == fiFlows implInfo
    && fiInRes absInfo == fiInRes implInfo
    && fiOutRes absInfo == fiOutRes implInfo
    && fiNeedsResBang absInfo == fiNeedsResBang implInfo
    && fiPartial absInfo == fiPartial implInfo


----------------------------------------------------------------
--                         Type Checking Procs
----------------------------------------------------------------

-- |Type check one strongly connected component in the call graph.  Returns True
--  if the inferred types are more specific than the old ones.  In this case, we
--  will have to rerun the typecheck after typechecking the other modules on
--  that list.
typecheckProcSCC :: SCC RoughProcSpec -> Compiler [TypeError]
typecheckProcSCC (AcyclicSCC proc) = do
    -- A single pass is always enough for non-cyclic SCCs
    logTypes $ "Type checking non-recursive proc " ++ show proc
    (_,reasons) <- typecheckProcDecl proc
    return reasons
typecheckProcSCC (CyclicSCC list) = do
    logTypes $ "**** Type checking recursive procs " ++
      intercalate ", " (List.map show list)
    (sccAgain,reasons) <-
        foldM (\(sccAgain,rs) proc -> do
                    (sccAgain',reasons) <- typecheckProcDecl proc
                    return (sccAgain || sccAgain', reasons++rs))
        (False, []) list
    if sccAgain
    then typecheckProcSCC $ CyclicSCC list
    else do
      logTypes $ "**** Completed checking of " ++
             intercalate ", " (show <$> list) ++
             " with " ++ show (length reasons) ++ " errors"
      return reasons


-- |Type check a list of procedure definitions and update the definitions stored
--  in the Compiler monad.  Returns a pair of a Bool saying whether any
--  defnition has been udpated, and a list of the type errors detected.
typecheckProcDecl :: RoughProcSpec -> Compiler (Bool,[TypeError])
typecheckProcDecl (RoughProc m name) = do
    logTypes $ "** Type checking decl of proc " ++ name
    reenterModule m
    defs <- getModuleImplementationField
            (Map.findWithDefault (error "missing proc definition")
             name . modProcs)
    logTypes $ "found " ++ (show . length) defs ++ " definition(s)"
    (revdefs,sccAgain,reasons) <-
        foldM (\(ds,sccAgain,rs) def -> do
                ((d,again),st) <- runStateT (typecheckProcDecl' def)
                                $ initTyping def m
                return (d:ds, sccAgain || again, typingErrs st++rs))
        ([],False,[]) defs
    updateModImplementation
      (\imp -> imp { modProcs = Map.insert name (reverse revdefs)
                                $ modProcs imp })
    logTypes $ "** New definition of " ++ name ++ ":"
    logTypes $ intercalate "\n" $ List.map (showProcDef 4) (reverse revdefs)
    -- XXX this shouldn't be necessary anymore, but keep it for now for safety
    unless (sccAgain || not (List.null reasons)) $
        mapM_ checkProcDefFullytyped revdefs
    reexitModule
    return (sccAgain,reasons)


----------------------------------------------------------------
--                       Resolving types and modes
--
-- This code resolves types and modes, including resolving overloaded
-- calls, handling implied modes, and appropriately ordering calls from
-- nested function application (which was not resolved during flattening).
-- We search for a valid resolution deterministically if possible.
--
-- To do this we first collect a list of all the calls in the proc body.
-- We process this maintaining 3 data structures:
--    * a typing:  a map from variable name to type;
--    * a resolution:  a mapping from original call to the selected proc spec;
--    * residue:  a list of unprocessed (delayed) calls with the list of
--      resolutions for each.
--
-- For each call, we collect the list of all possible resolutions, and
-- filter this down to the ones that match the argument types given the
-- current typing. If this is unique, we add it to the resolution mapping
-- and update the typing. If there are no matches, we check if there is a
-- unique resolution taking implied modes into account, and if so we select
-- it. If there are no resolutions at all, even allowing for implied modes,
-- then we can report a type error. If there are multiple matches, we add
-- this call to the residue and move on to the the call.
--
-- This process is repeated using the residue of the previous pass as the
-- input to the next one, repeating as long as the residue gets strictly
-- smaller.  Once it stops getting smaller, we select the remaining call
-- with the fewest resolutions and try selecting each resolution and then
-- processing the remainder of the residue with that "guess".  If only one
-- of the guesses leads to a valid typing, that is the correct typing;
-- otherwise we report a type error.


-- |An individual call, and information that is related to this call
data CallInfo
    = FirstInfo {                            -- A first order call
        fiProc         :: ProcSpec           -- ^the called proc
      , fiTypes        :: [TypeSpec]         -- ^its declared formal param types
      , fiFlows        :: [FlowDirection]    -- ^its formal param flows
      , fiDetism       :: Determinism        -- ^its determinism
      , fiImpurity     :: Impurity           -- ^its impurity
      , fiInRes        :: Set ResourceSpec   -- ^its input resources
      , fiOutRes       :: Set ResourceSpec   -- ^its output resources
      , fiNeedsResBang :: Bool               -- ^whether its calls need a bang
      , fiPartial      :: Bool               -- ^whether this call is partial
      , fiMatchedTypes :: [TypeSpec]         -- ^its formal types matched to this call
    } | HigherInfo {                         -- A higher order call
        hiFunc         :: Exp                -- ^variable being called
    } | TestInfo {                           -- A test call
        tiVar          :: Exp                -- ^variable holding test result
    } | MoveInfo {                           -- A "move" of the form from=?to
        moveFrom       :: Placed Exp,        -- ^Move from
        moveTo         :: Placed Exp         -- ^Variable to move to
    }
   deriving (Eq, Ord)


instance Show CallInfo where
    show (FirstInfo procSpec tys flows detism impurity inRes outRes _ partial matchedTys) =
        (if partial then "partial application of " else "")
        ++ showProcModifiers' (ProcModifiers detism MayInline impurity
                                RegularProc False)
        ++ show procSpec
        ++ "(" ++ intercalate "," (zipWith ((show .) . TypeFlow) tys flows) ++ ")"
        ++ " -> (" ++ intercalate "," (zipWith ((show .) . TypeFlow) matchedTys flows) ++ ")"
        ++ if Set.null inRes && Set.null outRes
            then ""
            else " use "
                 ++ intercalate ", "
                    ((resourceName <$> Set.toList inRes)
                     ++ (('?':) . resourceName <$> Set.toList outRes))
    show (HigherInfo fn) = "higher " ++ show fn
    show (TestInfo exp) = "test " ++ show exp
    show (MoveInfo from to) = show from ++ " = " ++ show to


-- |Check if a FirstInfo is for a proc with a single Bool output as last arg,
--  and if so, return Just the FirstInfo for the equivalent test proc
-- Higher order reification of bool fns to tests is handled in `matchTypes'
boolFnToTest :: CallInfo -> Maybe CallInfo
boolFnToTest info@FirstInfo{fiDetism=Det,
                            fiPartial=False,
                            fiTypes=tys,
                            fiMatchedTypes=matchedTys,
                            fiFlows=flows}
    | List.null tys = Nothing
    | last tys == boolType && last flows == ParamOut =
        Just $ info {fiDetism=SemiDet,
                     fiTypes=init tys,
                     fiMatchedTypes=init matchedTys,
                     fiFlows=init flows}
    | otherwise = Nothing
boolFnToTest _ = Nothing


-- |Check if ProcInfo is for a test proc, and if so, return a ProcInfo for
--  the Det proc with a single Bool output as last arg
-- Higher order reification of tests bool fns is handled in `matchTypes'
testToBoolFn :: CallInfo -> Maybe CallInfo
testToBoolFn info@FirstInfo{fiDetism=SemiDet,
                            fiPartial=False,
                            fiTypes=tys,
                            fiMatchedTypes=matchedTys,
                            fiFlows=flows}
    = Just $ info {fiDetism=Det,
                   fiTypes=tys ++ [boolType],
                   fiMatchedTypes=matchedTys ++ [boolType],
                   fiFlows=flows ++ [ParamOut]}
testToBoolFn _ = Nothing


-- |Check if ProcInfo can be transformed into a partial application, given a
-- list of FlowDirections. This returns Just if the final FlowDirection is ParamOut
-- if the call has an arity lower than expected or, in the case of a resourceful
-- call where the call does not have a ! prefix, at most 1 more than the expected
-- arity. The Bool returned indicates if the call should have a ! or not
procToPartial :: [FlowDirection] -> Bool -> CallInfo -> (Maybe CallInfo, Bool)
procToPartial callFlows hasBang info@FirstInfo{fiPartial=False,
                                               fiTypes=tys,
                                               fiMatchedTypes=matchedTys,
                                               fiFlows=flows,
                                               fiInRes=inRes,
                                               fiOutRes=outRes,
                                               fiNeedsResBang=resful,
                                               fiDetism=detism,
                                               fiImpurity=impurity}
    | not hasBang && not (List.null callFlows) && last callFlows == ParamOut
                  && (length callFlows <= length tys
                     || length callFlows <= length tys + 1 && usesResources)
        = (Just info{fiPartial=True,
                     fiTypes=closedTys ++ [higherTy],
                     fiMatchedTypes=closedMatchedTys ++ [higherMatchedTy],
                     fiFlows=closedFls ++ [ParamOut]}, needsBang)
  where
    nClosed = length callFlows - 1
    (closedTys, higherTys) = List.splitAt nClosed tys
    (closedMatchedTys, higherMatchedTys) = List.splitAt nClosed matchedTys
    (closedFls, higherFls) = List.splitAt nClosed flows
    usesResources = not (Set.null inRes) || not (Set.null outRes)
    needsBang = resful || impurity > Pure
    higherTy = HigherOrderType (normaliseModifiers
                                        $ ProcModifiers detism MayInline
                                            impurity RegularProc resful)
                           $ zipWith TypeFlow higherTys higherFls
    higherMatchedTy = HigherOrderType (normaliseModifiers
                                       $ ProcModifiers detism MayInline
                                           impurity RegularProc resful)
                          $ zipWith TypeFlow higherMatchedTys higherFls
procToPartial _ _ _ = (Nothing, False)


-- |A single call statement together with the determinism context in which
--  the call appears and a list of all the possible different parameter
--  list types (a list of types). This type is used to narrow down the
--  possible call typings.
data StmtTypings
    = StmtTypings {
            typingStmt::Placed Stmt,
            typingInfos::[CallInfo]
        }
    deriving (Eq,Show)


-- |Type check a single procedure definition, including resolving overloaded
-- calls, handling implied modes, and appropriately ordering calls from
-- nested function application.  We search for a valid resolution
-- deterministically if possible.
typecheckProcDecl' :: ProcDef -> Typed (ProcDef,Bool)
typecheckProcDecl' pdef = do
    let name = procName pdef
    logTyped $ "Type checking " ++ showProcName name
    let proto = procProto pdef
    let abstract = isJust $ procAbstract pdef
    let posParams = procProtoParams proto
    let params = content <$> posParams
    let boundedTypeParams = procBoundedTypeParams pdef
    let resources = procProtoResources proto
    let tmpCount = procTmpCount pdef
    let (ProcDefSrc def) = procImpln pdef
    let detism = procDetism pdef
    let pos = procPos pdef
    let vis = procVis pdef
    let inParams = Set.fromList $ paramName <$>
            List.filter (flowsIn . paramFlow) params
    let outParams = Set.fromList $ paramName <$>
            List.filter (flowsOut . paramFlow) params
    let inResources =
            List.map (resourceName . resourceFlowRes)
            $ List.filter (flowsIn . resourceFlowFlow) resources
    let outResources =
            List.map (resourceName . resourceFlowRes)
            $ List.filter (flowsIn . resourceFlowFlow) resources
    let inputs = Set.union inParams $ Set.fromList inResources
    when (vis == Public && any ((==AnyType) . paramType) params)
        $ typeError $ ReasonUndeclared name pos
    when abstract $ do
        tyMod <- gets tyModule
        trait <- lift $ getModule modTrait `inModule` tyMod
        if isNothing trait then typeError $ ReasonNotATrait name pos
        else do
            let nTraitParam = length $ List.filter (\(_, trait) -> typeModule trait == Just tyMod) boundedTypeParams
            when (nTraitParam /= 1) $ typeError $ ReasonWrongTraitParam name pos
    ifOK pdef $ do
        logTyping $ "** Type checking " ++ showProcName name ++ ": "
        logTyped $ "   with resources: " ++ show resources
        calls <- bodyCallsConstraints False def
        logTyped $ "   containing calls: " ++ showBody 8 calls
        -- logTyped $ "   inner resources: " ++ show (fst <$> bodyRes)
        let assignedVars =
                foldStmts
                    (const . const)
                    (\outs exp _ ->
                        outs `Set.union`
                            (expOutputs exp `Set.difference` expInputs exp))
                    inputs def
        logTyped $ "   with assigned vars: "
                    ++ intercalate ", " (Set.toList assignedVars)
        logTyped $ "Recording parameter types: "
                   ++ intercalate ", " (show <$> params)
        mapM_ (addDeclaredType name pos (length params)) $ zip params [1..]
        logTyped $ "Recording resource types: "
                   ++ intercalate ", " (show <$> resources)
        let (overloaded,okResources) =
              List.partition ((>1) . length . snd)
              $ List.map (mapSnd Set.toList)
              $ Map.toList
                $ List.foldl (\map spec ->
                                setMapInsert (resourceName spec) spec map)
                    Map.empty $ resourceFlowRes <$> resources
        lift
         $ mapM_ (errmsg pos . ("Overloaded resources "++) .
                intercalate ", " . (show <$>) . snd)
            overloaded
        mapM_ (uncurry $ addResourceType (ReasonResourceDef name))
            $ (, pos) <$> concatMap snd okResources
        ifOK pdef $ do
            mapM_ (placedApply (recordCasts name)) calls
            logTyping "*** Before calls "
            let procCalls = List.filter (isRealProcCall . content) calls
            -- let unifs = List.concatMap foreignTypeEquivs
            --             (content . fst <$> calls)
            -- mapM_ (uncurry $ unifyExprTypes pos) unifs
            calls' <- mapM (callInfos assignedVars) procCalls
            logTyping $ "  With calls:\n    "
                        ++ intercalate "\n    " (show <$> calls')
            let badCalls = List.map typingStmt
                        $ List.filter (List.null . typingInfos) calls'
            mapM_ (\pcall -> case content pcall of
                    ProcCall (First _ callee _) _ _ _ ->
                        typeError $ ReasonUndef name callee $ place pcall
                    _ -> shouldnt "typecheckProcDecl'"
                ) badCalls
            typecheckCalls calls' [] False
                $ List.filter (isForeign . content) calls
            ifOK pdef $ modeCheckProcDecl pdef


-- | If no type errors have been recorded, execute the enclosed code; otherwise
-- just return the specified proc definition.  This is probably only useful in
-- defining typecheckProcDecl'.

ifOK :: ProcDef -> Typed (ProcDef,Bool) -> Typed (ProcDef,Bool)
ifOK pdef body = do
    allGood <- validTyping
    if allGood then body else return (pdef,False)

-- | Get the TypingState of a given action, along with the result.
-- Does not modify the underlying Typing state
getTyping :: Typed a -> Typed (a, Typing)
getTyping action = do
    typing0 <- get
    result <- action
    typing <- get
    put typing0
    return (result, typing)


addDeclaredType :: ProcName -> OptPos -> Int -> (Param,Int) -> Typed ()
addDeclaredType procname pos arity (Param name typ flow _,argNum) = do
    typ' <- lookupTyped "proc declaration" pos typ
    logTyped $ "    type of '" ++ name ++ "' is " ++ show typ'
    constrainVarType (ReasonParam procname arity pos) name typ'


-- | Record the types of available resources as local variables
addResourceType :: (ResourceSpec -> OptPos -> TypeError)
                -> ResourceSpec -> OptPos  -> Typed ()
addResourceType errFn rspec pos = do
    resDef <- lift $ lookupResource rspec
    let (rspecs,implns) = unzip $ maybe [] Map.toList resDef
    zipWithM_ (liftM2 constrainVarType (`errFn` pos) resourceName)
          rspecs (resourceType <$> implns)



-- | Register variable types coming from explicit type constraints and type
-- casts.  Casts are only permitted on foreign call arguments, and only specify
-- the type of the receiving variable, while type constraints can appear
-- anywhere and constrain the type of both the source and destination
-- expressions.
recordCasts :: ProcName -> Stmt -> OptPos -> Typed ()
recordCasts caller instr@(ForeignCall "llvm" "move" _ [v1,v2]) pos = do
    logTyped $ "Recording casts in move instr " ++ show instr
    recordCast (Just "llvm") caller "move" v1 1
    recordCast (Just "llvm") caller "move" v2 2
    logTyped $ "Unifying move argument types " ++ show v1 ++ " and " ++ show v2
    t1 <- expType v1
    t2 <- expType v2
    void $ unifyTypes (ReasonEqual (content v1) (content v2) pos)
           t1 t2
recordCasts caller instr@(ForeignCall lang callee _ args) pos = do
    logTyped $ "Recording casts in foreign call " ++ show instr
    mapM_ (uncurry $ recordCast (Just lang) caller callee) $ zip args [1..]
recordCasts caller instr@(ProcCall (First _ callee _) _ _ args) pos = do
    logTyped $ "Recording casts in wybe call " ++ show instr
    mapM_ (uncurry $ recordCast Nothing caller callee) $ zip args [1..]
recordCasts caller instr@(ProcCall (Higher fn) _ _ args) _ = do
    logTyped $ "Recording casts in HO wybe call " ++ show instr
    mapM_ (uncurry $ recordCast Nothing caller $ show $ content fn) $ zip (fn:args) [0..]
recordCasts caller stmt _ =
    shouldnt $ "recordCasts of non-call statement " ++ show stmt


-- | Record the constraints on the contents of a single type constraint or type
-- cast.  Note that the Typed wrapper gives the type of the expression itself,
-- so this only needs to record the type of the variable inside the Typed
-- constructor.
recordCast :: Maybe Ident -> ProcName -> Ident -> Placed Exp -> Int -> Typed ()
recordCast mbLang caller callee pexp argNum =
    case content pexp of
        (Typed _ _ (Just _)) | isNothing mbLang
            -> typeError $ ReasonBadCast caller callee argNum pos
        (Typed exp ty Nothing)
            -> recordCast' mbLang caller callee argNum ty exp pos
        (Typed exp _ (Just ty))
            -> recordCast' mbLang caller callee argNum ty exp pos
        _   -> return ()
    where pos = place pexp

recordCast' :: Maybe Ident -> ProcName -> Ident -> Int -> TypeSpec -> Exp
            -> OptPos -> Typed ()
recordCast' _ caller callee argNum ty (Var name _ _) pos
    = constrainVarType (ReasonArgType False callee argNum pos) name ty
-- ignore all non-variable casts in foreigns, except for llvm moves
recordCast' (Just lang) _ callee _ _ _ _
    | not (lang == "llvm" && callee == "move") = return ()
recordCast' _ caller callee argNum ty exp@(IntValue _) pos
    = constrainType (ReasonBadConstraint caller callee argNum exp ty pos)
         integerTypeRep ty
recordCast' _ caller callee argNum ty exp@(CharValue _) pos
    = constrainType (ReasonBadConstraint caller callee argNum exp ty pos)
         integerTypeRep ty
recordCast' _ caller callee argNum ty exp@(FloatValue _) pos
    = constrainType (ReasonBadConstraint caller callee argNum exp ty pos)
        ((==FloatFamily) . typeFamily) ty
recordCast' _ caller callee argNum ty exp pos = do
    ty' <- expType (exp `maybePlace` pos)
    void $ unifyTypes (ReasonBadConstraint caller callee argNum exp ty pos) ty' ty


updateParamTypes :: [Placed Param] -> Typed [Placed Param]
updateParamTypes =
    mapM $ updatePlacedM (\p -> do
                            ty <- ultimateVarType (paramName p)
                            ty' <- updateTypeVarBounds ty
                            return p{paramType=ty'})


-- |Materialise inferred type-variable bounds into a type that will outlive
-- the @Typing@ state.
updateTypeVarBounds :: TypeSpec -> Typed TypeSpec
updateTypeVarBounds ty@TypeVariable{} = do
    dict <- gets tvarDict
    return ty { typeVariableBounds = effectiveTypeVarBoundsIn dict ty }
updateTypeVarBounds ty@TypeSpec{typeParams=params} = do
    params' <- mapM updateTypeVarBounds params
    return ty { typeParams = params' }
updateTypeVarBounds ty@HigherOrderType{higherTypeParams=flows} = do
    types <- mapM (updateTypeVarBounds . typeFlowType) flows
    return ty { higherTypeParams = zipWith TypeFlow types
                    (typeFlowMode <$> flows) }
updateTypeVarBounds ty = return ty


-- |Return a list of the proc and foreign calls recursively in a list of
-- statements, along with the resources that occur in `use` blocks.
bodyCallsConstraints :: Bool -> [Placed Stmt] -> Typed [Placed Stmt]
bodyCallsConstraints nested stmts =
    concat <$> mapM (bodyCallsConstraints' nested) stmts

bodyCallsConstraints' :: Bool -> Placed Stmt -> Typed [Placed Stmt]
bodyCallsConstraints' nested pstmt = do
    calls <- bodyCalls'' nested (content pstmt) (place pstmt)
    if nested
    then return calls
    else do
        let expCalls = foldStmts (const . const) expStmts [] [pstmt]
        expCalls' <- mapM (bodyCallsConstraints True) expCalls
        return $ calls ++ concat expCalls'

bodyCalls'' :: Bool -> Stmt -> OptPos -> Typed [Placed Stmt]
bodyCalls'' _ stmt@ProcCall{} pos = return [stmt `maybePlace` pos]
bodyCalls'' _ stmt@ForeignCall{} pos = return [stmt `maybePlace` pos]
bodyCalls'' nested (And stmts) _ = bodyCallsConstraints nested stmts
bodyCalls'' nested (Or stmts _ _) _ = bodyCallsConstraints nested stmts
bodyCalls'' nested (Not stmt) _ = bodyCallsConstraints nested [stmt]
bodyCalls'' nested (Cond cond thn els _ _ _) _ = do
    cond' <- bodyCallsConstraints nested [cond]
    thn' <- bodyCallsConstraints nested thn
    els' <- bodyCallsConstraints nested els
    return $ cond' ++ thn' ++ els'
bodyCalls'' nested (Loop stmts _ _) _ = bodyCallsConstraints nested stmts
bodyCalls'' nested (UseResources res _ stmts) pos = do
    mapM_ (flip (addResourceType ReasonUseType) pos) res
    bodyCallsConstraints nested stmts
bodyCalls'' _ For{} _ = shouldnt "bodyCalls: flattening left For stmt"
bodyCalls'' _ Case{} _ = shouldnt "bodyCalls: flattening left Case stmt"
bodyCalls'' _ (TestBool exp) pos = do
    ty <- expType $ exp `maybePlace` pos
    unifyTypes (ReasonExpType exp boolType pos) ty boolType
    return []
bodyCalls'' _ Nop _ = return []
bodyCalls'' _ Fail _ = return []
bodyCalls'' _ Break _ = return []
bodyCalls'' _ Next _ = return []


expStmts :: [[Placed Stmt]] -> Exp -> OptPos -> [[Placed Stmt]]
expStmts ss (AnonProc _ _ ls _ _) _ = ls:ss
expStmts ss _ _ = ss


-- |The statement is a ProcCall
isRealProcCall :: Stmt -> Bool
isRealProcCall ProcCall{} = True
isRealProcCall _ = False


-- |The statement is a ForeignCall
isForeign :: Stmt -> Bool
isForeign ForeignCall{} = True
isForeign _ = False


foreignTypeEquivs :: Stmt -> [(Placed Exp,Placed Exp)]
foreignTypeEquivs (ForeignCall "llvm" "move" _ [v1,v2]) = [(v1,v2)]
foreignTypeEquivs (ForeignCall "lpvm" "mutate" _ [v1,v2,_,_,_,_,_]) = [(v1,v2)]
foreignTypeEquivs _ = []


-- |Get matching CallInfos for the supplied statement (which must be a call)
callInfos :: Set VarName -> Placed Stmt -> Typed StmtTypings
callInfos vars pstmt = do
    let stmt = content pstmt
    case stmt of
        ProcCall (First m name procId) d resful args -> do
            logTyped $ "getting callInfos for First " ++ showModSpec m ++ " "
                        ++ showProcName name ++ " procID " ++ show procId
            varTy <- varType name >>= ultimateType
            -- XXX Shouldn't check for null module in case it's a
            -- module-qualified resource name
            let couldBeVar = List.null m && isNothing procId
                           && name `Set.member` vars
                couldBeHigher = isHigherOrder varTy || varTy == AnyType
                couldBeTest   = (boolType == varTy || varTy == AnyType)
                             && List.null args && not resful
            logTyped $ "  couldBeVar = " ++ show couldBeVar
                     ++ "; couldBeHigher = " ++ show couldBeHigher
                     ++ "; couldBeTest = " ++ show couldBeTest
            if couldBeVar && (couldBeHigher || couldBeTest)
            then let var = varGet name
                 in return $ StmtTypings pstmt $ [HigherInfo var | couldBeHigher]
                                              ++ [TestInfo var | couldBeTest]
            else do
                def <- gets tyProcDef
                procs <- case procId of
                    Nothing  -> lift $ case procVariant def of
                        InstantiatedDefaultProc _ traitMod -> do
                            actual <- callTargets m name
                            lexical <- callTargets m name `inModule` traitMod
                            return $ List.nub $ actual ++ lexical
                        _ -> callTargets m name
                    Just pid -> return [ProcSpec m name pid generalVersion]
                defs <- lift $ mapM getProcDef procs
                let visible = preferExplicitTraitImpl $ zip procs defs
                firstInfos <- mapM (uncurry $ flip firstInfo) visible
                let flows = flattenedExpFlow . content <$> args
                let partialInfos = List.map (fst . procToPartial flows resful) firstInfos
                let moveInfo = if List.null m && name == "="
                        then case (args, flattenedExpFlow . content <$> args) of
                            ([from, to], [ParamIn, ParamOut]) -> [MoveInfo from to]
                            ([to, from], [ParamOut, ParamIn]) -> [MoveInfo from to]
                            _ -> []
                        else []
                return $ StmtTypings pstmt $ moveInfo ++ firstInfos ++ catMaybes partialInfos
        ProcCall (Higher fn) _ _ _ ->
            return $ StmtTypings pstmt [HigherInfo $ content fn]
        _ ->
          shouldnt $ "callProcInfos with non-call statement "
                     ++ showStmt 4 stmt

firstInfo :: ProcDef -> ProcSpec -> Typed CallInfo
firstInfo def proc = do
    let proto = procProto def
        params = content <$> procProtoParams proto
        resources = procProtoResources proto
        realParams = List.filter ((==Ordinary) . paramFlowType) params
        typeFlows = paramTypeFlow <$> realParams
        types = typeFlowType <$> typeFlows
        flows = typeFlowMode <$> typeFlows
        inResources = Set.fromList
                        $ resourceFlowRes <$>
                            List.filter (flowsIn . resourceFlowFlow) resources
        outResources = Set.fromList
                        $ resourceFlowRes <$>
                            List.filter (flowsOut . resourceFlowFlow) resources
        needsResBang = not (all (isSpecialResource . resourceFlowRes) resources)
                         || any isResourcefulHigherOrder types
        detism = procDetism def
        imp = procImpurity def
    let typeBounds = typeVarBoundDict $ procBoundedTypeParams def
    types' <- refreshTypes typeBounds types
    return $ FirstInfo proc types' flows detism imp inResources outResources
                       needsResBang False types'


-- |Return the "primitive" expr of the specified expr.  This unwraps Typed
--  wrappers, giving the internal exp.
ultimateExp :: Exp -> Exp
ultimateExp (Typed expr _ _) = ultimateExp expr
ultimateExp expr = expr


-- |Type check a list of statement typings, resulting in a typing of all
--  variables.  Input is a list of statement typings plus a variable typing,
--  output is a final variable typing.  We thread through a residue
--  list of unresolved statement typings; when we reach the end of the
--  main list of statement typings, we reprocess the residue, providing
--  the last pass has resolved some statements.  Thus we make multiple
--  passes over the list of statement typings until it is empty.
--
--  If we complete a pass over the list without resolving any statements
--  and a residue remains, then we pick a statement with the fewest remaining
--  types and try all the types in turn.  If exactly one of these leads to
--  a valid typing, this is the correct one; otherwise it is a type error.
--
--  To handle a single call, we find the types of all arguments as determined
--  by the current typing, and match this list against each of the candidate
--  statement typings, filtering out invalid possibilities.  If a single
--  possibility remains, we commit to this.  If multiple possibilities remain,
--  we keep all of them as a residue and continue with other statements.  If
--  no possibilities remain, we determine that the statement typing is
--  inconsistent with the initial variable typing (a type error).
--
--  Parameters:
--  * The statement typings still to be checked in the current pass.
--  * The unresolved statement typings to retry in a later pass.
--  * Whether this pass has resolved at least one statement typing.
--  * Foreign statements whose type declarations are validated once all calls
--    have been resolved.
typecheckCalls :: [StmtTypings] -> [StmtTypings] -> Bool -> [Placed Stmt]
               -> Typed ()
typecheckCalls = typecheckCalls' False


-- |Like 'typecheckCalls', but with a flag to force its first call to be checked.
typecheckCalls' :: Bool -> [StmtTypings] -> [StmtTypings] -> Bool
                   -> [Placed Stmt] -> Typed ()
typecheckCalls' _ [] [] _ foreigns =
    mapM_ (placedApply validateForeign) foreigns
typecheckCalls' _ [] residue True foreigns =
    typecheckCalls' False residue [] False foreigns
typecheckCalls' _ [] residue@(overloaded:_) False foreigns = do
    let (typings@StmtTypings{typingInfos=infos},rest) = findMinimumTyping residue
    logTyped $ "Recursively checking types with " ++ show typings
    let (moves, nonMoves) = List.partition isMove infos
    let (partials, realCalls) = List.partition isPartial nonMoves
    List.foldr (typecheckCalls'' typings rest)
        (typeError (overloadErr typings) >> typecheckCalls [] [] False foreigns)
        [moves, realCalls, partials]
  where
    typecheckCalls'' _ _ [] alt = alt
    typecheckCalls'' typings rest infos alt = do
        typings' <- snd <$$> mapM (getTyping . typecheckCallWithInfo typings rest) infos
        let valid = List.filter (List.null . typingErrs . snd) $ zip infos typings'
        preferred <- lift $ mostSpecificMatch valid
        case (valid, preferred) of
            ([(_, typing)], _) -> do
                logTyped "Found one valid typing"
                put typing
            (_, Just (_, typing)) -> do
                logTyped "Found one most specific valid typing"
                put typing
            _ -> do
                logTyped $ "Still ambiguous: " ++ show (length valid)
                alt
    typecheckCallWithInfo typings rest info = do
        logTyped $ "-> Trying info " ++ show info
        typecheckCalls' True (typings{typingInfos=[info]}:rest) [] False foreigns
typecheckCalls' forceFirst (stmtTyping@(StmtTypings pstmt typs):calls)
        residue chg foreigns = do
    logTyped $ "Type checking call " ++ show pstmt
    logTyped $ "Candidate types:\n    " ++ intercalate "\n    " (show <$> typs)
    let (stmt, stmtPos) = unPlace pstmt
    let (mod, callee, pexps, resful)
            = case stmt of
                ProcCall (First mod callee _) _ resful pexps ->
                    (mod, callee, pexps, resful)
                ProcCall (Higher fn) _ resful pexps ->
                    ([], show $ content fn, pexps, resful)
                noncall -> shouldnt $ "typecheckCalls with non-call stmt"
                                        ++ show noncall
    actualTypes <- mapM expType pexps
    let actualModes = flattenedExpFlow . content <$> pexps
    logTyped $ "Actual types: " ++ show actualTypes
    name <- gets tyProcName
    matches <- mapM
               (matchTypes name callee stmtPos resful actualTypes actualModes)
               typs
    canonMatches <-
        mapM (\match -> (match, ) <$> uncurry (canonicaliseMatch stmtPos) match)
            $ catOKs matches
    let validTypes = fst <$> nubBy ((==) `on` snd) canonMatches
    preferredTypes <- preferTraitMatches actualTypes validTypes
    logTyped $ "Valid types = " ++ show (snd <$> preferredTypes)
    let matchErrs = concatMap errList matches
    case preferredTypes of
        [] -> do
            logTyped "Type error: no valid types for call"
            typeErrors matchErrs
        [(_,typing)] -> do
            let matchProcInfos = fst <$> preferredTypes
                stmtTyping' = stmtTyping {typingInfos = matchProcInfos}
            if not forceFirst && (not . Set.null $ unsolvedInputDependencies stmtTyping' (calls ++ residue))
            then do
                logTyped "Delaying call until its unresolved input dependencies is typed"
                typecheckCalls' False calls (stmtTyping':residue) chg foreigns
            else do
                put typing
                logTyping "Resulting typing = "
                typecheckCalls' False calls residue True foreigns
        _ -> do
            let matchProcInfos = fst <$> preferredTypes
            let stmtTyping' = stmtTyping {typingInfos = matchProcInfos}
            typecheckCalls' False calls (stmtTyping':residue)
                (chg || matchProcInfos /= typs) foreigns


-- |When inferring a private procedure's type, prefer a bounded trait candidate
-- over concrete implementations.  A fresh inferred variable carries no
-- information that could select a concrete overload, while the bounded
-- candidate supplies the trait constraint needed by the inferred signature.
preferTraitMatches :: [TypeSpec] -> [(CallInfo, Typing)]
                            -> Typed [(CallInfo, Typing)]
preferTraitMatches actualTypes matches
    | any (isMove . fst) matches = return matches
    | otherwise = do
        inferredParamVars <- currentInferredParamVars
        if Set.null inferredParamVars
        then return matches
        else do
            traitMatches <- filterM
                (isBoundedTraitCandidate inferredParamVars) matches
            return $ if List.null traitMatches then matches else traitMatches
  where
    isBoundedTraitCandidate inferredVars
                            (FirstInfo{fiPartial=False}, typing) =
        return $ any (hasTraitBound typing)
            (Set.toList $ inferredVars `Set.intersection`
                Set.unions (typeVarSet <$> actualTypes))
    isBoundedTraitCandidate _ _ = return False

    hasTraitBound typing name = not . Set.null $
        effectiveTypeVarBoundsIn (tvarDict typing)
            (TypeVariable name Set.empty)


-- |Find type variables that came from inferred parameters of the procedure
-- currently being checked.  Trait preference is an inference aid, not a
-- general overload-resolution rule: it must only affect a call that actually
-- carries one of those parameter variables.
currentInferredParamVars :: Typed (Set TypeVarName)
currentInferredParamVars = do
    def <- gets tyProcDef
    let inferredParamNames = [paramName param
              | procVis def == Private
              , param <- content <$> procProtoParams (procProto def)
              , paramType param == AnyType]
    types <- mapM (varType >=> ultimateType) inferredParamNames
    return $ Set.unions (typeVarSet <$> types)


-- | Pick a typing whose inputs depend on the fewest unresolved call outputs.
-- Prefer fewer ordinary candidates when the calls are otherwise independent.
findMinimumTyping :: [StmtTypings] -> (StmtTypings, [StmtTypings])
findMinimumTyping [] = shouldnt "findMinimumTyping"
findMinimumTyping (typing:typings) = go typings typing []
  where
    go [] selected acc = (selected, acc)
    go (typing:rest) selected acc
        | priority typing (selected:acc ++ rest) < priority selected (acc ++ typing:rest)
        = go rest typing (selected:acc)
        | otherwise
        = go rest selected (typing:acc)
    priority typing others =
        (Set.size (unsolvedInputDependencies typing others),
         length $ List.filter (not . isPartial) $ typingInfos typing)


-- |The set of values that consumed by a call and produced by other unresolved calls
unsolvedInputDependencies :: StmtTypings -> [StmtTypings] -> Set VarName
unsolvedInputDependencies typing unresolved =
    typingInputs typing `Set.intersection`
    Set.unions (List.map typingOutputs unresolved)


typingInputs :: StmtTypings -> Set VarName
typingInputs = stmtsInputs . (:[]) . typingStmt


typingOutputs :: StmtTypings -> Set VarName
typingOutputs StmtTypings{typingStmt=pstmt} =
    case content pstmt of
        ProcCall _ _ _ args -> pexpListOutputs args
        _ -> Set.empty

isPartial :: CallInfo -> Bool
isPartial FirstInfo{fiPartial=p} = p
isPartial _ = False


isMove :: CallInfo -> Bool
isMove MoveInfo{} = True
isMove _ = False


-- |Match up the argument types of a call with the parameter types of the
-- callee, producing a list of the actual types.  If this list contains
-- InvalidType, then the call would be a type error.
matchTypes :: Ident -> Ident -> OptPos -> Bool -> [TypeSpec] -> [FlowDirection]
           -> CallInfo -> Typed (MaybeErr (CallInfo,Typing))
matchTypes caller callee pos hasBang callTypes callFlows
        calleeInfo@FirstInfo{fiTypes=tys}
    -- Handle case where call arity is correct
    | sameLength callTypes tys
    = matchTypeList callee pos callTypes calleeInfo
    -- Handle case of SemiDet context call to bool function as a proc call
    | isJust testInfo && sameLength callTypes (fiTypes calleeInfo')
    = matchTypeList callee pos callTypes calleeInfo'
    -- Handle case of reified test call
    | isJust detCallInfo && sameLength callTypes (fiTypes calleeInfo'')
    = do
        match <- matchTypeList callee pos callTypes calleeInfo''
        case match of
            OK _ | all flowsOut $ fiFlows calleeInfo ->
                return $ Err [ReasonBadReification callee pos]
            _ -> return match
    -- Handle call with one in/out arg to proc with no in/out params, and
    -- one too few args.
    | notElem ParamInOut (fiFlows calleeInfo) && 1 == length extraTypes
      && sameLength callTypes' tys
    = matchTypeList callee pos callTypes' calleeInfo
    -- Else, we must have an arity error
    | otherwise = return $ Err [ReasonArity caller callee pos
                                (length callTypes) (length tys)]
    where testInfo = boolFnToTest calleeInfo
          calleeInfo' = fromJust testInfo
          detCallInfo = testToBoolFn calleeInfo
          calleeInfo'' = fromJust detCallInfo
          extraTypes = catMaybes
                       $ zipWith
                         (\t f -> if f==ParamInOut then Just t else Nothing)
                         callTypes callFlows
          callTypes' = callTypes ++ extraTypes
          callFlows' = List.map (\f -> if f==ParamInOut then ParamIn else f)
                        callFlows
                       ++ [ParamOut]
matchTypes caller callee pos _ callTypes callFlows
        calleeInfo@(HigherInfo fn) = do
    let callTFs = zipWith TypeFlow callTypes callFlows
    fnTy <- expType (maybePlace fn pos) >>= ultimateType
    logTyped $ "Checking higher call " ++ show fn ++ ":" ++ show fnTy
            ++ " with type " ++ show callTFs
    typing <-
        getTyping $ case fnTy of
            HigherOrderType mods tfs ->
                -- This handles the reification of higher order tests <-> bool fns
                -- For first order cases, see `boolFnToTest' and `testToBoolFn'
                let nCallTFs = length callTFs
                    nTFs = length tfs
                    tfs' | nCallTFs == nTFs - 1
                           && last tfs == TypeFlow boolType ParamOut
                           && modifierDetism mods == Det -- reified tesst
                         = init tfs
                         | nCallTFs == nTFs + 1
                           && last callTFs == TypeFlow boolType ParamOut
                           && modifierDetism mods == SemiDet -- de-reified test
                         = tfs ++ [last callTFs]
                         | otherwise = tfs
                in if nCallTFs == length tfs'
                then do
                    unifyTypeList' callee pos callTypes (typeFlowType <$> tfs')
                    zipWith3M_ (\f1 f2 i ->
                        unless (f1 == f2)
                            $ typeError $ ReasonHigherFlow caller callee i f1 f2 pos)
                        (typeFlowMode <$> callTFs) (typeFlowMode <$> tfs) [1..]
                else typeError $ ReasonArity caller callee pos nCallTFs (length tfs')
            _ ->
                void $ unifyTypes (ReasonHigher caller callee pos)
                        fnTy $ HigherOrderType defaultProcModifiers callTFs
    let typing' = snd typing
    checkNoNewErrs typing' calleeInfo
matchTypes caller calleee pos _ _ _
        calleeInfo@(TestInfo exp) = do
    ty <- expType $ maybePlace exp pos
    logTyped $ "Checking test " ++ show exp ++ ":" ++ show ty
    typing <- snd <$> getTyping (unifyTypes (ReasonExpType exp boolType pos)
                                    boolType ty)
    checkNoNewErrs typing calleeInfo
matchTypes caller calleee pos _ _ _
        calleeInfo@(MoveInfo from to) = do
    [fromTy, toTy] <- mapM expType [from,to]
    logTyped $ "Checking move " ++ show from ++ ":" ++ show fromTy ++ " = " ++ show to ++ ":" ++ show toTy
    typing <- snd <$> getTyping (unifyTypes (ReasonEqual (content from) (content to) pos)
                                    fromTy toTy)
    checkNoNewErrs typing calleeInfo


checkNoNewErrs :: Typing -> CallInfo -> Typed (MaybeErr (CallInfo,Typing))
checkNoNewErrs typing@Typing{typingErrs=errs} info = do
    errsBefore <- gets typingErrs
    return $ if sameLength errsBefore errs
    then OK (info, typing)
    else Err errs


matchTypeList :: Ident -> OptPos -> [TypeSpec] -> CallInfo
               -> Typed (MaybeErr (CallInfo,Typing))
matchTypeList callee pos callTypes
        calleeInfo@FirstInfo{fiPartial=partial,
                             fiTypes=calleeTypes} = do
    logTyped $ "Matching types " ++ show callTypes
               ++ " with " ++ show calleeInfo
    (matches, typing)
        <- getTyping $ unifyTypeList' callee pos callTypes calleeTypes
    let mismatches = List.map fst $ List.filter (invalidType . snd)
                       $ zip [1..] matches
    unsatisfiedBounds <- unsatisfiedBoundErrors pos typing
    return $ if List.null mismatches && List.null unsatisfiedBounds
    then OK (calleeInfo{fiMatchedTypes=matches}, typing)
    else Err $ [ReasonArgType partial callee n pos | n <- mismatches]
            ++ unsatisfiedBounds ++ typingErrs typing
matchTypeList _ _ _ info = shouldnt $ "matchTypeList on " ++ show info



unifyTypeList' :: ProcName -> OptPos -> [TypeSpec] -> [TypeSpec] -> Typed [TypeSpec]
unifyTypeList' callee pos callerTypes calleeTypes
    = zipWith3M unifyArg [1..] callerTypes calleeTypes >>= mapM ultimateType
    where
        unifyArg n callerTy calleeTy = do
            mismatch <- typeVarMismatch callerTy calleeTy
            if mismatch
                then return InvalidType
                else unifyTypes (ReasonArgType False callee n pos) callerTy calleeTy


-- |Report each trait a typing requires a type variable of an annotated parameter
-- to implement that isn't guaranteed by the bounds the variable was declared
-- with, either directly or through a blanket trait implementation.  A variable
-- declared without bounds has no bounds, so it guarantees nothing.
unsatisfiedBoundErrors :: OptPos -> Typing -> Typed [TypeError]
unsatisfiedBoundErrors pos typing = do
    knownImpls <- lift $ getModuleImplementationField modKnownTraitImpls
    let guaranteed name declared bound =
            any (sameTraitConstraint bound) declared
            || case resolveTraitImpl
                    (TraitImplSpec bound $ TypeVariable name declared) knownImpls of
                TraitImplResolved{} -> True
                _                   -> False
    return
        [ ReasonUnsatisfiedBound (procName def) param name bound pos
        | (name, declared) <- Map.toList annotatedBounds
        , let param = head [paramName p | p <- annotated
                                    , name `Set.member` typeVarSet (paramType p)]
        , bound <- Set.toAscList $ effectiveTypeVarBoundsIn (tvarDict typing)
                                    (TypeVariable name Set.empty)
        , not $ guaranteed name declared bound
        ]
  where
    def = tyProcDef typing
    annotated = List.filter
        ((`Set.member` procAnnotatedParams def) . paramName)
        $ content <$> procProtoParams (procProto def)
    annotatedBounds = Map.unionsWith Set.union
        $ declaredTypeVarBounds . paramType <$> annotated


invalidType :: TypeSpec -> Bool
invalidType InvalidType = True
invalidType (TypeSpec _ _ params) = any invalidType params
invalidType (HigherOrderType _ tfs) = any (invalidType . typeFlowType) tfs
invalidType _ = False


-- |A bounded caller parameter type cannot be passed to a concrete parameter
-- just because it has trait bounds.  Bounded variables produced inside the
-- body are allowed through to unification, which can check known trait
-- implementations and specialize outputs.
typeVarMismatch :: TypeSpec -> TypeSpec -> Typed Bool
typeVarMismatch callerTy@TypeVariable{} calleeTy = do
    callerBounds <- typeVarBounds callerTy
    if Set.null callerBounds
        then return False
        else case calleeTy of
            TypeVariable{} -> return False
            _ -> typeVarFromInputParam callerTy
typeVarMismatch _ _ = return False


-- |Return true if the type variable appears in an input parameter of the proc
-- currently being checked.
typeVarFromInputParam :: TypeSpec -> Typed Bool
typeVarFromInputParam ty = do
    def <- gets tyProcDef
    let inputParams =
            [param
              | param <- content <$> procProtoParams (procProto def)
              , flowsIn (paramFlow param)]
        declaredVars = Set.unions $ typeVarSet . paramType <$> inputParams
    inferredTypes <- mapM (varType . paramName) inputParams
    let inferredVars = Set.unions $ typeVarSet <$> inferredTypes
        inputParamVars = declaredVars `Set.union` inferredVars
    return $ not . Set.null $ typeVarSet ty `Set.intersection` inputParamVars


typeVarBoundDict :: [TypeVarBound] -> TypeVarDict
typeVarBoundDict = Map.fromListWith mergeBounds . List.map toBound
  where
    toBound (name, bound) = (name, Right $ Set.singleton bound)
    mergeBounds (Right left) (Right right) = Right $ left `Set.union` right
    mergeBounds left _ = left


-- | Refresh all type variables in a list of TypeSpecs.  The source dictionary
-- supplies constraints that are not present on every TypeVariable occurrence.
refreshTypes :: TypeVarDict -> [TypeSpec] -> Typed [TypeSpec]
refreshTypes sourceDict tys = do
    tyVarCount <- gets typeVarCounter
    let ((tys', canonicalDict), tyVarCount') =
            canonicalise tyVarCount sourceDict tys
    modify (\s -> s { typeVarCounter=tyVarCount'
                     , tvarDict=canonicalDict `Map.union` tvarDict s })
    when (tys /= tys')
        $ logTyped $ "Refreshed types " ++ show tys ++ " with " ++ show tys'
    return tys'


canonicaliseMatch :: OptPos -> CallInfo -> Typing
                  -> Typed ([TypeSpec], TypeVarDict)
canonicaliseMatch pos callInfo typing = do
    (ultimateTypes, resolvedTyping) <-
        getTyping (put typing >> callInfoTypes callInfo >>= mapM ultimateType)
    return $ fst $ canonicalise 0 (tvarDict resolvedTyping) ultimateTypes
  where
    callInfoTypes FirstInfo{fiMatchedTypes=tys} = return tys
    callInfoTypes (HigherInfo exp) = (:[]) <$> expType' exp pos
    callInfoTypes (TestInfo exp) = (:[]) <$> expType' exp pos
    callInfoTypes (MoveInfo from to) = mapM expType [from,to]


----------------------------------------------------------------
--                            Mode Checking
--
-- Once type checking is complete and a unique type for each variable is
-- determined, we select the proc invoked at each call, and check that the code
-- is mode-correct, determinism-correct, and Impurity-correct.  Rather than
-- inferring mode, determinism, and Impurity, and then reporting errors where they
-- conflict with the declarations, our approach to checking these things is, as
-- much as possible, to point out the call that violates the declared
-- characteristics.  This is possible because mode, determinism, and Impurity must
-- be declared, and because most of these things are non-decreasing over
-- statement sequences.  For example, code that is SemiDet will not meet a call
-- that will suddenly make the statement sequence Det, nor will Impure code meet
-- a call that makes it Pure.  That means we can check code by simply reporting
-- the first call that violates the declared characteristic.  The exception to
-- this is that code that is Det or SemiDet does become Failure or Terminal by
-- meeting a call that is; we handle this by keeping track of whether or not a
-- sequence has included a Failure or Terminal call, and reporting if this
-- aspect was violated at the end of the sequence.
----------------------------------------------------------------


-- | A binding state reflects whether execution will reach a given program
-- point, if so, whether execution can succeed or fail, and if it can reach
-- there in success, the set of variables that will definitely be defined
-- (bound).  It comprises a determinism, the set of variables that will
-- definitely be bound at that program point, and the set of variables that
-- will definitely reach the loop exit point.  For both sets of variables,
-- Nothing indicates the universal set.



----------------------------------------------------------------
--                       The Moded Monad
----------------------------------------------------------------

-- |The Moded monad is a state transformer monad carrying the
--  binding state over the Typed monad.
type Moded = StateT BindingState Typed


data BindingState = BindingState {
        -- | The determinism context in which this stmt appears
        bindingDetism    :: Determinism,
        -- | The purity context in which this stmt appears
        bindingImpurity  :: Impurity,
        -- | The resources in scope where this stmt appears
        bindingResources :: Set ResourceSpec,
        -- | The variables defined when this stmt appears
        bindingVars      :: UnivSet VarName,
        -- | The variables defined at the current loop exit
        bindingBreakVars :: UnivSet VarName,
        -- | The variables that could have been re-assigned
        bindingReassigned:: Set VarName,
        -- | The name of the proc being analysed
        bindingProcName :: Ident
        }


instance Show BindingState where
    show (BindingState detism impurity resources boundVars breakVars reass proc) =
        impurityFullName impurity ++ " " ++ determinismFullName detism
        ++ " computation binding " ++ showUnivSet id boundVars
        ++ ", reassigning = " ++ showSet show reass
        ++ ", break set = " ++ showUnivSet id breakVars
        ++ ", with resources " ++ showSet show resources
        ++ ", in defn of " ++ showProcName proc


-- | Record that the specified set of variables are bound.  Also note any
-- variables that have been re-assigned.
bindVars :: Set VarName -> Moded ()
bindVars vars = do
    reassigning <- gets (USet.toSet Set.empty
                        . USet.intersection (USet.fromSet vars)
                        . bindingVars)
    modify $ addBindings vars
    modify $ \st -> st { bindingReassigned =
                            reassigning `Set.union` bindingReassigned st }


showBindingState :: Moded ()
showBindingState = get >>= (logModed . show)


withBindings :: BindingState -> Moded t -> Typed (t, BindingState)
withBindings bind typed = runStateT typed bind


getsTy :: (Typing -> t) -> Moded t
getsTy = lift . gets


impurityFullName :: Impurity -> String
impurityFullName Pure = "pure"
impurityFullName PromisedPure = "promised pure"
impurityFullName impurity = impurityName impurity


-- | A determinism name suitable for user messages
determinismFullName :: Determinism -> String
determinismFullName Det = "normal (total)"
determinismFullName detism = determinismName detism


-- | Is this binding state guaranteed to succeed?
mustSucceed :: Moded Bool
mustSucceed = gets $ (==Det) . bindingDetism


-- | Is this binding state guaranteed to fail?
mustFail :: Moded Bool
mustFail = gets $ (==Failure) . bindingDetism


-- | Initial BindingState for the specified proc definition, with nothing bound
-- and no breaks seen.
initBindingState :: ProcDef -> BindingState
initBindingState pdef =
    BindingState Det impurity resources emptyUnivSet UniversalSet Set.empty proc
    where impurity = expectedImpurity $ procImpurity pdef
          resources = Set.map resourceFlowRes
                        (Set.fromList $ procProtoResources $ procProto pdef)
          proc = procName pdef


-- | BindingState for a failing computation (every possible variable is bound if
-- this succeeds, but it won't succeed).
failingBindingState :: BindingState -> BindingState
failingBindingState state =
    BindingState Failure Pure (bindingResources state) UniversalSet UniversalSet
                 Set.empty (bindingProcName state)


-- | BindingState at the top of a loop, based on state before the loop.
-- Variables can't disappear during a loop, so the variables at the loop head
-- will always be exactly those defined before the loop.  The variables
-- available at the loop exit will be the intersection of the sets of variables
-- defined at all loop breaks, so we initialise the set of break variables to
-- the universal set.
loopEntryBindingState :: Moded ()
loopEntryBindingState =
    modify $ \before -> before {bindingBreakVars = UniversalSet}


-- | Convert the BindingState after a loop body to the BindingState after the
-- loop, based on the state before loop entry .  The determinism after the
-- loop will be the same as before; the bound variables will the intersection of
-- the variables defined at all breaks.  If this is a nested loop, then we
-- restore the set of variables from before entering the inner loop.
postLoopBindingState :: BindingState -> Moded ()
postLoopBindingState before =
    modify $ \loop -> loop {bindingDetism = bindingDetism before
                           ,bindingVars = bindingBreakVars loop
                           ,bindingBreakVars = bindingBreakVars before}


-- | The intersection of two Maybe (Set a), where Nothing denotes the universal
-- set.
intersectMaybeSets :: Ord a => Maybe (Set a) -> Maybe (Set a) -> Maybe (Set a)
intersectMaybeSets Nothing mset = mset
intersectMaybeSets mset Nothing = mset
intersectMaybeSets (Just mset1) (Just mset2) =
    Just $ Set.intersection mset1 mset2


-- | the join of two BindingStates.
joinState :: BindingState -> BindingState -> BindingState
joinState (BindingState detism1 impurity1 resources1 boundVs1 breakVs1 reass1 p)
          (BindingState detism2 impurity2 resources2 boundVs2 breakVs2 reass2 _) =
           BindingState detism  impurity  resources  boundVs  breakVs reass p
  where detism    = determinismJoin detism1 detism2
        impurity  = max impurity1 impurity2
        resources = resources1 `Set.intersection` resources2
        breakVs = breakVs1 `USet.intersection` breakVs2
        boundVs = boundVs1 `USet.intersection` boundVs2
        reass     = reass1 `Set.union` reass2


-- | Combine the two BindingStates of a disjunction.
disjunctionState :: BindingState -> BindingState -> BindingState
disjunctionState (BindingState detism1 impurity1 resources1 boundVs1 breakVs1 reass1 p)
          (BindingState detism2 impurity2 resources2 boundVs2 breakVs2 reass2 _) =
           BindingState detism  impurity  resources  boundVs  breakVs reass p
  where detism    = disjunctionDeterminism detism1 detism2
        impurity  = max impurity1 impurity2
        resources = resources1 `Set.intersection` resources2
        breakVs = breakVs1 `USet.intersection` breakVs2
        boundVs = boundVs1 `USet.intersection` boundVs2
        reass     = reass1 `Set.union` reass2


-- | Add some bindings to a BindingState
addBindings :: Set VarName -> BindingState -> BindingState
addBindings vars st@BindingState{bindingDetism=Terminal} = st
addBindings vars st@BindingState{bindingDetism=Failure}  = st
addBindings vars st@BindingState{bindingDetism=Det} =
    st {bindingVars=FiniteSet vars `USet.union` bindingVars st}
addBindings vars st@BindingState{bindingDetism=SemiDet} =
    st {bindingVars=FiniteSet vars `USet.union` bindingVars st}


-- | Execute the moded computation with variable reassignments initialised
-- to empty, and return the final set of variable reassignments in addition to
-- the computation result.  The set of reassignments at the end is the union of
-- its initial state and the reassignments of the specified computation.
withReassignments :: Moded t -> Moded (t, Set VarName)
withReassignments moded = do
    oldReassigns <- gets bindingReassigned
    modify $ \st -> st { bindingReassigned = Set.empty }
    result <- moded
    newReassigns <- gets bindingReassigned
    modify $ \st -> st { bindingReassigned =
                            newReassigns `Set.union` oldReassigns}
    return (result, newReassigns)



-- | Make the currenting binding state deterministic
forceDet :: Moded ()
forceDet =
    modify $ \st -> st {bindingDetism = determinismSucceed $ bindingDetism st}


-- | Returns the definitely failing version of the specified binding state.
forceFailure :: Moded ()
forceFailure =
    modify $ \st -> st {bindingVars = UniversalSet,
                        bindingDetism = determinismFail $ bindingDetism st}


-- | Returns the binding state after a statement with the specified determinism that
--   definitely binds the specified variables.
bindingStateSeq :: Determinism -> Impurity -> Set VarName -> Moded ()
bindingStateSeq stmtDetism impurity outputs = do
    detism' <- gets ((`determinismSeq` stmtDetism) . bindingDetism)
    impurity' <- gets ((`impuritySeq` impurity). bindingImpurity)
    if determinismProceding detism'
        then bindVars outputs
        else modify $ \st -> st { bindingVars=UniversalSet }
    modify $ \st -> st {bindingDetism=detism', bindingImpurity=impurity'}


-- | Returns the binding state after a next statement entered in the specified
-- binding state.
bindingStateAfterNext :: Moded ()
bindingStateAfterNext =
    modify $ \st -> st {bindingDetism=Terminal, bindingVars=UniversalSet}


-- | Returns the binding state after a break statement entered in the specified
-- binding state.
bindingStateAfterBreak :: Moded ()
bindingStateAfterBreak =
    modify $ \st -> st { bindingDetism=Terminal, bindingVars=UniversalSet
                       , bindingBreakVars=bindingVars st
                            `USet.intersection` bindingBreakVars st
                       }


-- | which of a set of expected bindings will be unbound if execution reach this
-- binding state
missingBindings :: Set VarName -> BindingState -> Set VarName
missingBindings vars st = vars `subtractUnivSet` bindingVars st


-- | Is the specified variable defined in the specified binding state?
assignedIn :: VarName -> BindingState -> Bool
assignedIn var bstate = var `USet.member` bindingVars bstate


-- |Return a list of (actual,formal) argument mode pairs.
actualFormalModes :: [(FlowDirection,Bool,Maybe VarName)] -> CallInfo
                  -> [(FlowDirection,FlowDirection)]
actualFormalModes modes FirstInfo{fiFlows=flows} =
    zip flows (sel1 <$> modes)
actualFormalModes _ info = shouldnt $ "actualFormalModes on " ++ show info


-- |Match up the argument modes of a call with the available parameter
-- modes of the callee.  Determine if all actual arguments are instantiated
-- if the corresponding parameter is an input.
matchModeList :: [(FlowDirection,Bool,Maybe VarName)]
              -> CallInfo -> Bool
matchModeList modes info@FirstInfo{fiPartial=False, fiFlows=flows}
    = sameLength modes flows
    -- Check that no param is in/in-out where formal is out,
    -- ie formal = ParamOut ==> actual = ParamOut
      && all ((/=ParamOut) . snd ||| (==ParamOut) . fst)
            (actualFormalModes modes info)
matchModeList _ _ = False


-- |Match up the argument modes of a call with the available parameter
-- modes of the callee.  Determine if the call mode exactly matches the
-- proc mode.
exactModeMatch :: [(FlowDirection,Bool,Maybe VarName)]
               -> CallInfo -> Bool
exactModeMatch modes info@FirstInfo{fiPartial=False}
    = all (uncurry (==)) $ actualFormalModes modes info
exactModeMatch modes info@FirstInfo{fiPartial=True}
    = all (==(ParamIn,ParamIn)) (init formalModes)
        && last formalModes == (ParamOut, ParamOut)
    where formalModes = actualFormalModes modes info
exactModeMatch _ HigherInfo{} = True
exactModeMatch _ TestInfo{} = True
exactModeMatch _ MoveInfo{} = True


-- |An explicit procedure with the same signature shadows a generated default
-- in ordinary overload resolution.
preferExplicitTraitImpl :: [(ProcSpec, ProcDef)] -> [(ProcSpec, ProcDef)]
preferExplicitTraitImpl candidates = List.filter keep candidates
  where
    explicit = [def | (_, def) <- candidates, not $ isInstantiatedDefaultProc def]
    keep (_, def)
        | isInstantiatedDefaultProc def =
            not $ any (matchProcSignatures def) explicit
        | otherwise = True


-- |Return true if every param type in the first @CallInfo@ is strictly more general
-- than that in the second @CallInfo@
paramsMoreGeneral :: Map TraitImplSpec KnownTraitImpl
                       -> (CallInfo, Typing) -> (CallInfo, Typing) -> Bool
paramsMoreGeneral traitImpls general specific =
    let generalTypes = callInfoTypes $ fst general
        specificTypes = callInfoTypes $ fst specific
        generalDict = tvarDict $ snd general
        specificDict = tvarDict $ snd specific
        satisfiesBound bound ty = case resolveTraitImpl
                (TraitImplSpec bound ty) traitImpls of
            TraitImplResolved{} -> True
            _ -> False
        callInfoTypes FirstInfo{fiTypes=types} = types
        callInfoTypes _ = []
        accepts gd sd = typePatternsMoreGeneral gd sd satisfiesBound
    in accepts generalDict specificDict generalTypes specificTypes
        && not (accepts specificDict generalDict specificTypes generalTypes)


-- |Choose a unique candidate whose parameter types are strictly less general
-- than every other candidate's parameter types
mostSpecificMatch :: [(CallInfo, Typing)]
                   -> Compiler (Maybe (CallInfo, Typing))
mostSpecificMatch matches = do
    traitImpls <- getModuleImplementationField modKnownTraitImpls
    declared <- mapM declaredBounds matches
    let compared = zip matches declared
    return $ case [match | (match, d) <- compared
                         , mostSpecific traitImpls compared match d] of
        [match] -> Just match
        _ -> Nothing
  where
    mostSpecific traitImpls compared match d =
        all (\(other, otherDeclared) ->
                sameMatch match other
                || paramsMoreGeneral traitImpls otherDeclared d)
            compared
    declaredBounds m@(info@FirstInfo{fiProc=spec, fiTypes=tys}, typing) = do
        def <- getProcDef spec
        let params = content <$> procProtoParams (procProto def)
            declTys = paramType <$> List.filter ((==Ordinary) . paramFlowType) params
            procBounds = procBoundedTypeParams def
            declared (TypeVariable n own, TypeVariable d _) =
                [(n, Right $ own `Set.union` Set.fromList
                        [b | (d', b) <- procBounds, d' == d])]
            declared _ = []
            dict = Map.fromList $ concatMap declared $ zip tys declTys
        return (info, typing{tvarDict = Map.union dict $ tvarDict typing})
    declaredBounds m = return m
    sameMatch (FirstInfo{fiProc=left}, _)
              (FirstInfo{fiProc=right}, _) = left == right
    sameMatch _ _ = False


overloadErr :: StmtTypings -> TypeError
overloadErr StmtTypings{typingStmt=call,typingInfos=candidates} =
    -- XXX Need to give list of matching procs
    ReasonOverload (infoDescription <$> candidates) $ place call

infoDescription :: CallInfo -> String
infoDescription FirstInfo{fiProc=pspec, fiPartial=partial} =
    show pspec ++ (if partial then " (partial)" else "")
infoDescription info = show info


-- | Mode check a proc definition, producing a new proc definition and a Boolean
-- indicating whether the new definition is different from the input one.

modeCheckProcDecl :: ProcDef -> Typed (ProcDef,Bool)
modeCheckProcDecl pdef = do
    let name = procName pdef
    logTyped $ "Type checking " ++ showProcName name
    let proto = procProto pdef
    let abstract = isJust $ procAbstract pdef
    let posParams = procProtoParams proto
    let params = content <$> posParams
    let resources = Set.fromList $ procProtoResources proto
    let (ProcDefSrc def) = procImpln pdef
    let detism = procDetism pdef
    let pos = procPos pdef
    let inParams = Set.fromList $ paramName <$>
            List.filter (flowsIn . paramFlow) params
    let outParams = Set.fromList $ paramName <$>
            List.filter (flowsOut . paramFlow) params
    let inResources =
            Set.map (resourceName . resourceFlowRes)
            $ Set.filter (flowsIn . resourceFlowFlow) resources
    let outResources =
            Set.map (resourceName . resourceFlowRes)
            $ Set.filter (flowsIn . resourceFlowFlow) resources
    let inputs = Set.union inParams inResources
    logTyped $ "Now mode checking proc " ++ name
    let bound = addBindings inputs $ initBindingState pdef
    logTyped $ "bound vars: " ++ show bound
    ((def', assigned), tmpCount')
        <- withCounter (procTmpCount pdef)
            $ withBindings bound
                $ modecheckStmts True def
    logTyped $ "Mode checked body   : " ++ show def'
    logTyped $ "Vars defined by body: " ++ show assigned
    logTyped $ "Output parameters   : "
                ++ intercalate ", " (Set.toList outParams)
    logTyped $ "Output resources    : "
                ++ intercalate ", " (Set.toList outResources)
    let modeErrs =
            [ReasonResourceUndef name res pos |
               not abstract,
               res <- Set.toList $ missingBindings outResources assigned]
            ++
            [ReasonOutputUndef name param pos |
               not abstract,
               param <- Set.toList $ missingBindings outParams assigned]
            ++ detismCheck name pos detism (bindingDetism assigned)
    typeErrors modeErrs
    get >>= unsatisfiedBoundErrors pos >>= typeErrors
    params' <- updateParamTypes posParams
    let proto' = proto { procProtoParams = params' }
    boundedTypeParams' <- lift $ minimiseTypeVarBounds $ getBoundedTypeParams params'
    let pdef' = pdef { procProto = proto',
                        procTmpCount = tmpCount',
                        procBoundedTypeParams = boundedTypeParams',
                        procImpln = ProcDefSrc def' }
    sccAgain <- (&& params' /= posParams) <$> validTyping
    logTyped $ "===== "
                ++ (if sccAgain then "" else "NO ")
                ++ "Need to check again."
    when sccAgain
        (logTyped $ "\n-----------------OLD:"
                    ++ showProcDef 4 pdef
                    ++ "\n-----------------NEW:"
                    ++ showProcDef 4 pdef' ++ "\n")
    return (pdef',sccAgain)


-- |Given type assignments to variables, resolve modes in a proc body, building
--  a revised, properly moded body, or indicate a mode error. This must handle
--  several cases:
--  * Test statements must be handled, determining which stmts in a test context
--    are actually tests, and reporting an error for tests outside a test
--    context
--  * Implied modes:  in a test context, allow in mode where out mode is
--    expected by assigning a fresh temp variable and generating an = test of
--    the variable against the in value.
--  * In-out call mode where an out-only argument is expected.
--  * Reaching the end of a Terminal or Failure statement sequence with a weaker
--    determinism.
--  This code threads a set of assigned variables through, which starts as
--  the set of in parameter names.
modecheckStmts :: Bool -> [Placed Stmt] -> Moded [Placed Stmt]
modecheckStmts final [] = do
    declDetism <- getsTy tyDeterminism
    actualDetism <- gets bindingDetism
    name <- getsTy tyProcName
    pos <- getsTy tyPos
    logModed $ "Mode check "
        ++ (if final then "end of " else "stmt sequence in ")++ show declDetism ++ " " ++ showProcName name
    return []
modecheckStmts final (pstmt:pstmts) = do
    logModed $ "Mode check stmt " ++ showStmt 16 (content pstmt)
    name <- getsTy tyProcName
    let final' = final && List.null pstmts
    pstmt' <- placedApply (modecheckStmt final') pstmt
    logAssigned "Now assigned = "
    (pstmt'++) <$> modecheckStmts final pstmts


-- |Mode check a single statement, returning a list of moded statements, plus a
--  set of variables bound by this statement, and a list of errors.  When this
--  is called, all variable and type variable types have already been
--  established in the Typed monad.
--
--  We select a mode as follows:
--    0.  If some input arguments are not assigned, report an uninitialised
--        variable error.
--    1.  If there is an exact match for the current instantiation state, select
--        it.
--    2.  If this is a test context and there is a match for the current
--        instantiation state (allowing ParamIn arguments where the parameter is
--        ParamOut), select it, and transform by replacing each non-identical
--        flow ParamIn argument with a fresh ParamOut variable, and adding an =
--        test call to test the fresh variable against the actual ParamIn
--        argument.
--    3.  If there is a match (possibly with some ParamIn args where ParamOut is
--        expected), then select that mode but delay the call.
--    4.  Otherwise report a mode error.
--
--    In case there are multiple modes that match one of those criteria, select
--    the first that matches.

modecheckStmt :: Bool -> Stmt -> OptPos -> Moded [Placed Stmt]
modecheckStmt final
    stmt@(ProcCall pspec@(First cmod cname pid) d resourceful args) pos = do
    logModed $ "Mode checking call   : " ++ show stmt
    logAssigned "    with assigned    : "

    detism <- gets bindingDetism
    proc <- gets bindingProcName
    when (detism == Terminal)
        $ modeErrors [ReasonUnnreachable proc pos]

    -- Find arg types and expand type variables
    (args', argStmts) <- modeCheckExps args
    assignedVars <- getsTy (Map.keysSet . typingDict)
    infos <- lift $ typingInfos <$> callInfos assignedVars (maybePlace stmt pos)
    actualTypes <- lift $ mapM (expType >=> ultimateType) args'
    logModed $ "    actual types     : " ++ show actualTypes
    actualModes <- mapM expMode args'
    logModed $ "    actual modes     : " ++ show actualModes
    name <- getsTy tyProcName
    checkFlowErrors False False cname pos actualModes [] $ do
        typeMatches <- lift $ catOKs <$> mapM
                    (matchTypes name cname pos resourceful actualTypes (sel1 <$> actualModes))
                    infos
        logModed $ "Type-correct modes   : " ++ show typeMatches
        -- All the possibly matching modes
        let modeMatches
                = List.filter (matchModeList actualModes . fst) typeMatches
        logModed $ "Possible mode matches: " ++ show modeMatches
        let exactMatches
                = List.filter (exactModeMatch actualModes . fst) typeMatches
        logModed $ "Exact mode matches: " ++ show exactMatches
        let stmt' = ProcCall (First cmod cname pid) d resourceful args'
        (argStmts ++) <$> case (exactMatches, modeMatches) of
            (_:_, _) -> do
                finaliseBestMatch resourceful final pos args' stmt' exactMatches
            ([], _:_) -> do
                finaliseBestMatch resourceful final pos args' stmt' modeMatches
            _ -> do
                -- XXX handle case of !var for an input, with missing output arg
                logModed $ "Checking for !arg in function call"
                let (regularArgs,extraArgs) =
                        unzip $ List.map (placedApply splitInOutArgs) args'
                let extraArgs' = catMaybes extraArgs
                let args'' = regularArgs ++ extraArgs'
                if length extraArgs' == 1
                    then modecheckStmt final
                        (ProcCall pspec d resourceful args'') pos
                    else do
                        logModed $ "Mode errors in call"
                        modeError $ ReasonUndefinedFlow cname pos
                        return []
modecheckStmt final stmt@(ProcCall (Higher fn) d resourceful args)
        pos = do
    logModed $ "Mode checking higher : " ++ show stmt
    logAssigned "    with assigned    : "

    detism <- gets bindingDetism
    when (detism == Terminal)
        $ modeErrors [ReasonUnnreachable (show fn) pos]

    (fnArgs', fnArgsStmts) <- modeCheckExps (fn:args)
    actualTypes@(fnTy:_) <- lift $ mapM (expType >=> ultimateType) fnArgs'
    logModed $ "    actual types     : " ++ show actualTypes
    actualModes <- mapM expMode fnArgs'
    logModed $ "    actual modes     : " ++ show actualModes
    checkFlowErrors False True (show $ innerExp $ content fn)
                    pos actualModes []
      $ do
        let typeflows = List.zipWith TypeFlow actualTypes
                      $ sel1 <$> actualModes
        let (fn':args') = List.zipWith setPExpTypeFlow typeflows fnArgs'
        detism <- getsTy tyDeterminism
        case fnTy of
            HigherOrderType mods fnTyFlows -> do
                let detism' = case on compare length (tail typeflows) fnTyFlows of
                        LT -> SemiDet -- de-reified test
                        GT -> Det     -- reified test
                        EQ -> modifierDetism mods
                    imp = modifierImpurity mods
                prevImpurity <- gets bindingImpurity
                bindingStateSeq detism' imp (pexpListOutputs fnArgs')
                modeErrors
                    $ detismPurityErrors pos "higher-order term" (show $ innerExp $ content fn)
                        detism prevImpurity resourceful
                        detism' imp (modifierResourceful mods)
                return $ fnArgsStmts ++ [maybePlace (ProcCall (Higher fn') detism' resourceful args') pos]
            _ -> shouldnt $ "modecheckStmt on higher typed " ++ show fnTy
modecheckStmt final stmt@(ForeignCall lang cname flags args) pos = do
    (extraArgs,extraStmts,flags') <-
            if "test" `elem` flags
                then do
                    var <- lift $ genSym
                    let ty = if lang == "llvm" then boolType else intType
                    return ([varSetTyped var ty `maybePlace` pos],
                            [TestBool (varGetTyped var ty) `maybePlace` pos],
                            List.delete "test" flags)
                else return ([],[],flags)
    logModed $ "Mode checking foreign call " ++ show stmt
    logAssigned "    with assigned "
    (args', argStmts) <- modeCheckExps $ args ++ extraArgs
    actualTypes <- lift $ mapM (expType >=> ultimateType) args'
    actualModes <- mapM expMode args'
    checkFlowErrors True False ("foreign " ++ lang ++ " " ++ cname)
                    pos actualModes []
      $ do
            let typeflows = List.zipWith TypeFlow actualTypes
                            $ sel1 <$> actualModes
            logModed $ "    types and modes = " ++ show typeflows
            let actualImpurity = flagsImpurity flags
            impurity <- gets bindingImpurity
            let stmtDetism = flagsDetism flags
            let kind = "foreign proc"
            detism <- getsTy tyDeterminism
            let errs = [ReasonDeterminism kind cname stmtDetism detism pos
                       | Det `determinismLEQ` detism
                         && not (stmtDetism `determinismLEQ` detism)]
                       ++ [ReasonPurity kind cname actualImpurity impurity pos
                          | actualImpurity > impurity]
            modeErrors errs
            let args'' = zipWith setPExpTypeFlow typeflows args'
            let stmt' = ForeignCall lang cname flags' args''
            let vars = pexpListOutputs args''
            logModed $ "New instr = " ++ show stmt'
            bindingStateSeq stmtDetism impurity vars
            return $ argStmts ++ (maybePlace stmt' pos : extraStmts)
modecheckStmt final Nop pos = do
    logModed "Mode checking Nop"
    return [maybePlace Nop pos]
modecheckStmt final Fail pos = do
    logModed "Mode checking Fail"
    forceFailure
    return [maybePlace Fail pos]
modecheckStmt final
    stmt@(Cond tstStmt thnStmts elsStmts _ _ res) pos = do
    logModed $ "Mode checking conditional " ++ show stmt
    initialState <- get
    boundVarsBeforeCond <- gets (USet.toSet Set.empty . bindingVars)
    (tstStmt',condReassigns)
        <- withReassignments $ withDeterminism SemiDet
            $ placedApplyM (modecheckStmt False) tstStmt
    testSucceeds <- mustSucceed
    testFails <- mustFail
    logAssigned "Assigned after test: "
    bound <- gets bindingVars
    condBindings <- lift $ mapFromUnivSetM ultimateVarType Set.empty bound
    logModed $ "Reassigned by test: " ++ showSet show condReassigns
    -- Only save/restore variables bound before the cond
    (saves,restores) <- unzip <$>
             lift (mapM saveRestore
                    $ Set.toList
                    $ Set.intersection boundVarsBeforeCond condReassigns)
    forceDet
    thnStmts' <- modecheckStmts final thnStmts
    logAssigned "Assigned after then branch: "
    afterThen <- get
    put initialState
    elsStmts' <- modecheckStmts final elsStmts
    afterElse <- get
    logAssigned "Assigned after else branch: "
    if testSucceeds -- is condition guaranteed to succeed?
      then do
        put afterThen
        logAssigned "Assigned by succeeding conditional: "
        return $ tstStmt'++thnStmts'
      else if testFails -- is condition guaranteed to fail?
      then do
        put afterElse
        logAssigned "Assigned by failing conditional: "
        impurity <- lift2 $ stmtsImpurity tstStmt'
        if impurity > Pure
            -- if the test is non-pure, need to keep the test around
            then return $ Not (seqToStmt tstStmt') `maybePlace` pos:elsStmts'
            -- otherwise, the cond must fail and wont bind anything
            else return elsStmts'
      else do
        put $ afterThen `joinState` afterElse
        logAssigned "Assigned after conditional: "
        finalVars <- gets bindingVars
        bindings <- lift $ mapFromUnivSetM ultimateVarType Set.empty finalVars
        return $ saves
                 ++  [maybePlace (Cond (seqToStmt tstStmt') thnStmts'
                            (restores ++ elsStmts')
                            (Just condBindings) (Just bindings) res)
                pos]
modecheckStmt final stmt@(TestBool exp) pos = do
    logModed $ "Mode checking test " ++ show exp
    let exp' = [maybePlace (TestBool $ setExpTypeFlow (TypeFlow boolType ParamIn) exp) pos]
    case expIsConstant exp of
      Just (IntValue 0) -> forceFailure >> return exp'
      Just (IntValue 1) -> return [maybePlace Nop pos]
      _                 -> bindingStateSeq SemiDet Pure Set.empty
                           >> return exp'
modecheckStmt final stmt@(Loop stmts _ res) pos = do
    logModed $ "Mode checking loop " ++ show stmt
    before <- get
    let startVars = toSet Set.empty $ bindingVars before
    loopEntryBindingState
    -- XXX `final` is wrong:  checking for a terminal loop is not this easy
    stmts' <- modecheckStmts final stmts
    logAssigned "Assigned by loop: "
    breakVars <- gets bindingBreakVars
    vars <- lift $ mapFromUnivSetM ultimateVarType startVars breakVars
    logModed $ "Loop exit vars: " ++ show vars
    postLoopBindingState before
    return [maybePlace (Loop stmts' (Just vars) res) pos]
modecheckStmt final stmt@(UseResources resources _ stmts) pos = do
    initResources <- gets bindingResources
    logModed $ "Mode checking use ... in stmt " ++ show stmt
    canonRes <- lift2 (concatMapM (canonicaliseResourceSpec pos "use block") resources)
    let resources' = fst <$> canonRes
    let resVars = USet.fromList $ resourceName <$> resources'
    resfulBoundPre <- resfulBoundVars resVars
    let innerResources = List.foldr Set.insert initResources resources'
    modify $ \assigned -> assigned { bindingResources = innerResources }
    stmts' <- modecheckStmts final stmts
    resfulBoundPost <- resfulBoundVars resVars
    boundVars <- gets bindingVars
    let vars = whenFinite (Set.\\ (Map.keysSet resfulBoundPost
                                    Set.\\ Map.keysSet resfulBoundPre)) boundVars
    modify $ \st -> st { bindingResources = initResources, bindingVars = vars }
    return
        [maybePlace (UseResources resources' (Just resfulBoundPre) stmts')
          pos]
  where
    resfulBoundVars resVars = do
        boundVars <- gets bindingVars
        varTys <- lift $ mapFromUnivSetM ultimateVarType
                    (USet.toSet Set.empty boundVars) boundVars
        let filter nm ty = nm `USet.member` resVars
                        || isResourcefulHigherOrder ty
        return $ Map.filterWithKey filter varTys
-- XXX Need to implement these correctly:
modecheckStmt final stmt@(And stmts) pos = do
    logModed $ "Mode checking conjunction " ++ show stmt
    stmts' <- modecheckStmts final stmts
    succeeds <- mustSucceed
    if succeeds
        then return stmts'
        else return [maybePlace (And stmts') pos]
modecheckStmt final stmt@(Or disj _ res) pos = do
    logModed $ "Mode checking disjunction " ++ show stmt
    logAssigned "With assigned: "
    failingState <- gets failingBindingState
    disj' <- modecheckDisj final [] failingState disj
    vars <- gets bindingVars
    varDict <- lift $ mapFromUnivSetM ultimateVarType Set.empty vars
    return [maybePlace (Or disj' (Just varDict) res) pos]
modecheckStmt final (Not stmt) pos = do
    logModed $ "Mode checking negation " ++ show stmt
    stateBefore <- get
    stmt' <- placedApplyM (modecheckStmt final) stmt
    put stateBefore
    return [maybePlace (Not (seqToStmt stmt')) pos]
modecheckStmt final stmt@For{} pos =
    shouldnt $ "For statement left by unbranching: " ++ show stmt
modecheckStmt final stmt@Case{} pos =
    shouldnt $ "Case statement left by unbranching: " ++ show stmt
modecheckStmt final Break pos = do
    logAssigned "Mode checking break with assigned="
    bindingStateAfterBreak
    return [maybePlace Break pos]
modecheckStmt final Next pos = do
    logAssigned "Mode checking continue with assigned="
    bindingStateAfterNext
    return [maybePlace Next pos]


-- |Split a FlowsInOut argument into a FlowsIn and a FlowsOut argument.
-- Arguments that are not FlowsInOut are returned as (arg,Nothing), while
-- those that are are returned as (arg1, Just arg2), where arg1 is the FlowsIn
-- version of the arg and arg2 is the FlowsOut version.
splitInOutArgs :: Exp -> OptPos -> (Placed Exp, Maybe (Placed Exp))
splitInOutArgs (Var v ParamInOut ft) pos =
    (maybePlace (Var v ParamIn ft) pos,
     Just (maybePlace (Var v ParamOut ft) pos))
splitInOutArgs (Typed (Var v ParamInOut ft) ty cty) pos =
    (maybePlace (Typed (Var v ParamIn ft) ty cty) pos,
     Just (maybePlace (Typed (Var v ParamOut ft) ty cty) pos))
splitInOutArgs (AnonParamVar i ParamInOut) pos =
    (maybePlace (AnonParamVar i ParamIn) pos,
     Just (maybePlace (AnonParamVar i ParamOut) pos))
splitInOutArgs (Typed (AnonParamVar i ParamInOut) ty cty) pos =
    (maybePlace (Typed (AnonParamVar i ParamIn) ty cty) pos,
     Just (maybePlace (Typed (AnonParamVar i ParamOut) ty cty) pos))
splitInOutArgs exp pos = (maybePlace exp pos, Nothing)


-- | Mode check a list of Placed Exps,
-- returning the mode checked Placed Exps and any extra statements required for the expression
modeCheckExps :: [Placed Exp] -> Moded ([Placed Exp], [Placed Stmt])
modeCheckExps [] = return ([], [])
modeCheckExps (pexp:pexps) = do
    logModed $ "Mode check exp " ++ show exp
    (pexp', stmt) <- placedApply modeCheckExp pexp
    logModed $ "Mode check exp resulted in " ++ show (content pexp')
    (pexps', stmts) <- modeCheckExps pexps
    return (pexp' : pexps', List.map (`maybePlace` pos) stmt ++ stmts)
  where (exp, pos) = unPlace pexp


-- | Mode check an Expression
-- This performs mode checking on the inner Stmts inside an AnonProc,
-- and replaced WybeSting constants with a fresh variable, genearting an additional statement to construct
-- the value
modeCheckExp :: Exp -> OptPos -> Moded (Placed Exp, [Stmt])
modeCheckExp
        exp@(AnonProc mods@ProcModifiers{modifierDetism=detism} params ss _ res)
        pos = do
    logModed $ "Mode checking AnonProc " ++ show exp
    let inArgs = List.foldl collectInParams Set.empty params
    initAssigned <- get
    bindVars inArgs
    ss' <- withDeterminism detism $ modecheckStmts True ss
    put initAssigned
    let paramVars = expVar . content . paramToVar <$> params
    let toClose = stmtsInputs ss' `Set.difference` Set.fromList paramVars
    vars <- gets bindingVars
    varDict <- lift $ mapFromUnivSetM ultimateVarType Set.empty vars
    let closed = Map.filterWithKey (const . flip Set.member toClose) varDict
    params' <- (content <$>) <$> lift (updateParamTypes ((`maybePlace` pos) <$> params))
    return (maybePlace (AnonProc mods params' ss' (Just closed) res) pos, [])
modeCheckExp (Typed exp ty cast) pos = do
    ty' <- lift $ ultimateType ty
    cast' <- lift $ forM cast ultimateType
    (exp', stmts) <- modeCheckExp exp pos
    return (maybePlace (Typed (content exp') ty' cast') pos, stmts)
modeCheckExp (StringValue str WybeString) pos = do
    var <- lift genSym
    modify $ addBindings $ Set.singleton var
    let setVar = varSetTyped var stringType
    (name, args) <- case str of
        [] -> return ("empty", [setVar])
        [ch] -> return ("singleton", [Typed (CharValue ch) charType Nothing, setVar])
        _ -> do
            cStringArg <- lift2 $ cStringExpr str
            return ("unsafe_cstring_to_string", [cStringArg, iVal (length str) `withType` intType, setVar])
    return (varGetTyped var stringType `maybePlace` pos,
            [ProcCall (First ["wybe","string"] name $ Just 0) Det False $ (`maybePlace` pos) <$> args])
modeCheckExp exp pos =
    return (maybePlace exp pos, [])


-- | Check for flow errors in the given list of flows
checkFlowErrors :: Bool -> Bool -> String -> OptPos
                -> [(FlowDirection, Bool, Maybe VarName)]
                -> a -> Moded a -> Moded a
checkFlowErrors isForeign isHigherOrder name pos flows thn doEls = do
    let numbering = [if isHigherOrder then 0 else 1 ..]
    let flowErrs = [ReasonArgFlow name num pos
                   | ((mode,avail,_),num) <- zip flows numbering
                   , not avail && (if isForeign
                                   then mode == ParamIn
                                   else flowsIn mode)]
    if List.null flowErrs
    then doEls
    else do
        logModed "mode error in foreign call"
        modeErrors flowErrs
        return thn


-- |Add in-flowing params to a set of varnames
collectInParams :: Set.Set VarName -> Param -> Set.Set VarName
collectInParams s (Param n _ flow _)
    | flowsIn flow = Set.insert n s
collectInParams s _ = s


modecheckDisj :: Bool -> [Placed Stmt] -> BindingState -> [Placed Stmt]
              -> Moded [Placed Stmt]
modecheckDisj final _ disjAssigned [] = do
    put disjAssigned
    return []
modecheckDisj final preRestores disjAssigned (stmt:stmts) = do
    -- The last disjunct in a disjunction must have the same determinism
    -- required of the whole disjunction; others can be SemiDet.
    beforeDisj <- get
    detism <- getsTy tyDeterminism
    let detism1 = if List.null stmts then detism else SemiDet
    boundVarsBeforeDisj <- gets (USet.toSet Set.empty . bindingVars)
    (disj1, reassigns) <- withReassignments $ withDeterminism detism1
                $ placedApply (modecheckStmt final) stmt
    -- Only save/restore variables bound before the disj
    (saves,restores) <- unzip <$>
             lift (mapM saveRestore
                    $ Set.toList
                    $ Set.intersection boundVarsBeforeDisj reassigns)
    let saves' = if List.null stmts then [] else saves
    -- XXX Must handle rolling back reassignments
    afterDisjunct <- get
    put beforeDisj
    let disj1' = seqToStmt $ preRestores ++ saves' ++ disj1
    let disjAssigned' = disjunctionState disjAssigned afterDisjunct
    (disj1':) <$> modecheckDisj final restores disjAssigned' stmts


-- |Choose the best match from candidates and finalise the call
finaliseBestMatch :: Bool -> Bool -> OptPos -> [Placed Exp] -> Stmt
                  -> [(CallInfo, Typing)] -> Moded [Placed Stmt]
finaliseBestMatch resourceful final pos args' stmt' matches = do
    actualTypes <- lift $ mapM (expType >=> ultimateType) args'
    matches' <- lift $ preferTraitMatches actualTypes matches
    preferred <- lift2 $ mostSpecificMatch matches'
    let ((match, typing), rest, warn) = case preferred of
            Just selected ->
                (selected, List.delete selected matches', False)
            Nothing ->
                (head matches', tail matches', True)
    lift $ put typing
    when (warn && not (List.null rest)) $
        modeError $ ReasonWarnMultipleMatches match (fst <$> rest) pos
    finaliseCall resourceful final pos args' match stmt'


-- |Produce a typed statement sequence, the binding state, and final temp count
-- from a single proc call.
finaliseCall :: Bool -> Bool -> OptPos -> [Placed Exp]
             -> CallInfo -> Stmt -> Moded [Placed Stmt]
finaliseCall resourceful final pos args
             match@FirstInfo{ fiProc=matchProc
                            , fiDetism=matchDetism
                            , fiImpurity=matchImpurity
                            , fiInRes=inResources
                            , fiOutRes=outResources
                            , fiNeedsResBang=needsResBang
                            , fiPartial=isPartial} stmt = do
    let matchName = procSpecName matchProc
    let allResources = inResources `Set.union` outResources
    assigned <- get
    let impurity = bindingImpurity assigned
    let currResources = bindingResources assigned
    let isPartial = fiPartial match
    tys <- lift $ mapM (expType >=> ultimateType) args
    (args',stmts) <- lift $ matchArguments (zipWith TypeFlow tys (fiFlows match)) args
    let outOfScope = allResources `Set.difference`
                    (currResources `Set.union` specialResourcesSet)
    let specials = Set.map resourceName
                   $ inResources `Set.intersection` specialResourcesSet
    avail <- gets (USet.toSet Set.empty . bindingVars)
    detism <- getsTy tyDeterminism
    modeErrors $
            detismPurityErrors pos "proc" (show matchProc)
                detism impurity resourceful
                matchDetism matchImpurity needsResBang
            ++ [ReasonResourceOutOfScope matchName res pos
                | res <- Set.toList outOfScope]
            ++ [ReasonResourceUnavail matchName res pos
                | res <- Set.toList
                    $ missingBindings
                      (Set.map resourceName
                       (inResources Set.\\ specialResourcesSet
                                    Set.\\ outOfScope))
                      assigned]
    let specials = Set.map resourceName
                 $ inResources `Set.intersection` specialResourcesSet
    if isPartial
    then do
        let result = last args'
        resultTy <- lift $ expType result
        let closed = init args'
        let partial = Closure matchProc closed `withType` resultTy
        logModed $ "Finalising call as partial: " ++ show partial
        name <- getsTy tyProcName
        modeErrors
              [ReasonResourceUnavail ("partial application of " ++ name) res pos
              | res <- Set.toList specials]
        modecheckStmt final
            (ForeignCall "llvm" "move" [] [partial `maybePlace` pos, result]) pos
    else do
        let stmt' = ProcCall (First (procSpecMod matchProc) (procSpecName matchProc)
                                    (Just $ procSpecID matchProc))
                    matchDetism resourceful args'
        logModed $ "Finalising call    :  " ++ show stmt'
        logModed $ "Input resources    :  " ++ simpleShowSet inResources
        logModed $ "Output resources   :  " ++ simpleShowSet outResources
        logModed $ "Specials in call   :  " ++ simpleShowSet specials
        logModed $ "Available vars     :  " ++ simpleShowSet avail
        logModed $ "Available resources:  " ++ simpleShowSet (bindingResources assigned)
        specialInstrs <-
            mapM (\r -> do
                    logModed $ "Checking special resource: " ++ r
                    let (f,ty) = fromMaybe (const (cStringExpr "Unknown"),
                                            cStringType)
                                $ Map.lookup r specialResources
                    f' <- lift2 $ f $ maybePlace stmt pos
                    logModed $ "Special resource value: " ++ show f'
                    return $ move f' (varSetTyped r ty)
                ) $ Set.elems $ specials Set.\\ avail
        bindVars (Set.map resourceName outResources)
        bindingStateSeq matchDetism matchImpurity (pexpListOutputs args')
        logModed $ "Generated special stmts = " ++ show specialInstrs
        logModed $ "New instr = " ++ show stmt'
        logModed $ "Generated extra stmts = " ++ show stmts
        (specialInstrs ++).(maybePlace stmt' pos :)
            <$> modecheckStmts final stmts
finaliseCall resourceful final pos args (HigherInfo fn) _ = do
    detism <- getsTy tyDeterminism
    modecheckStmt final
        (ProcCall (Higher $ fn `maybePlace` pos) detism resourceful args) pos
finaliseCall resourceful final pos args (TestInfo exp) _ =
    modecheckStmt final (TestBool exp) pos
finaliseCall resourceful final pos args (MoveInfo from to) stmt =
    modecheckStmt final (ForeignCall "llvm" "move" [] [from, to]) pos


-- |Report assorted purity errors in the named proc.  If isHO is true, then
-- the proc name is actually a HO variable used for the call, otherwise it's
-- the real proc name.
detismPurityErrors :: OptPos -> String -> Ident
                   -> Determinism -> Impurity -> Bool
                   -> Determinism -> Impurity -> Bool -> [TypeError]
detismPurityErrors pos kind name contextDetism contextImpurity
    banged detism impurity usesResources =
    -- XXX Should postpone detism errors until we see if we
    -- can work out if the test is certain to succeed.
    -- Perhaps add mutual exclusion inference to the mode
    -- checker.
    [ReasonDeterminism kind name detism contextDetism pos
    | Det `determinismLEQ` contextDetism
        && not (detism `determinismLEQ` contextDetism)]
    ++ [ReasonPurity kind name impurity contextImpurity pos
        | impurity > contextImpurity]
    ++ [ReasonLooksPure kind name impurity pos
        | impurity > Pure && not banged]
    ++ [ReasonActuallyPure kind name impurity pos
        | impurity == Pure && banged && not usesResources]


matchArguments :: [TypeFlow] -> [Placed Exp] -> Typed ([Placed Exp],[Placed Stmt])
matchArguments [] [] = return ([],[])
matchArguments [] _ = shouldnt "matchArguments arity mismatch"
matchArguments _ [] = shouldnt "matchArguments arity mismatch"
matchArguments (typeflow:typeflows) (arg:args) = do
    (arg', stmts1) <- matchArgument typeflow arg
    (args', stmts2) <- matchArguments typeflows args
    return (arg':args', stmts1++stmts2)


-- |Transform an argument as supplied to match the param it is passed to.  This
-- includes handling implied modes by generating a fresh variable to pass in the
-- call, and generating code to match it with the provided input.  Thus also
-- attaches the correct type to the argument.
matchArgument :: TypeFlow -> Placed Exp -> Typed (Placed Exp,[Placed Stmt])
matchArgument typeflow pArg
    | ParamOut == typeFlowMode typeflow
      && ParamIn == flattenedExpFlow arg = do
          var <- genSym
          let inTypeFlow = typeflow {typeFlowMode = ParamIn}
              arg' = setPExpTypeFlow inTypeFlow pArg
              setVar = setExpTypeFlow typeflow (varSet var) `maybePlace` pos
              getVar = setExpTypeFlow inTypeFlow (varGet var) `maybePlace` pos
              call = ProcCall (regularProc "=") SemiDet False [getVar, arg']
          return (setVar, [maybePlace call pos])
    | otherwise = return (setPExpTypeFlow typeflow pArg,[])
  where (arg, pos) = unPlace pArg


-- |Return a list of error messages for too weak a determinism at the end of a
-- statement sequence.
detismCheck :: ProcName -> OptPos -> Determinism -> Determinism -> [TypeError]
detismCheck name pos expectedDetism actualDetism
    -- XXX Report ReasonUndeclaredTerminal if appropriate, when terminalness is
    -- analysed correctly.
    | not (actualDetism `determinismLEQ` expectedDetism)
      = [ReasonWeakDetism name actualDetism expectedDetism pos]
    | otherwise = []


----------------------------------------------------------------
--                    Check foreign calls
----------------------------------------------------------------

-- | Add the specified type error if the specified test fails
reportErrorUnless :: TypeError -> Bool -> Typed ()
reportErrorUnless err False = typeError err
reportErrorUnless err True = return ()


-- | Make sure a foreign call is valid; otherwise report an error
validateForeign :: Stmt -> OptPos -> Typed ()
validateForeign stmt@(ForeignCall lang name tags args) pos = do
    argTypes <- mapM (expType >=> ultimateType) args
    let argTypes' =
            if "test" `elem` tags
                then if lang == "llvm"
                     then argTypes ++ [boolType]
                     else argTypes ++ [intType]
                else argTypes
    maybeReps <- lift $ mapM lookupTypeRepresentation argTypes'
    let numberedMaybes = zip maybeReps [1..]
    let untyped = snd <$> List.filter (isNothing . fst) numberedMaybes
    if List.null untyped
      then do
        let argReps = List.filter (not . repIsPhantom)
                      $ trustFromJust "validateForeign" <$> maybeReps
        logTyped $ "Type checking foreign " ++ lang ++ " call "
                   ++ unwords (name:tags)
                   ++ "(" ++ intercalate ", " (show <$> argReps) ++ ")"
        validateForeignCall lang name tags argReps stmt pos
      else
        typeErrors (flip (ReasonForeignArgType name) pos <$> untyped)
validateForeign stmt _ =
    shouldnt $ "validateForeign of non-foreign stmt " ++ showStmt 4 stmt


-- | Make sure a foreign call is valid; otherwise report an error
validateForeignCall :: String -> ProcName -> [String] -> [TypeRepresentation]
                    -> Stmt -> OptPos -> Typed ()
-- just assume C calls are OK
validateForeignCall "c" _ _ _ _ _  = return ()
-- A move with no non-phantom arguments:  all OK
validateForeignCall "llvm" "move" _ [] stmt pos = return ()
validateForeignCall "llvm" "move" _ [inRep,outRep] stmt pos
  | compatibleReps inRep outRep = return ()
  | otherwise       = typeError (ReasonWrongOutput "move" outRep inRep pos)
validateForeignCall "llvm" "move" _ argReps stmt pos =
    typeError (ReasonForeignArity "move" (length argReps) 2 pos)
validateForeignCall "llvm" name flags argReps stmt pos =
    case argReps of
        [inRep1,inRep2,outRep] ->
          case Map.lookup name llvmMapBinop of
             Just (BinOpInfo _ fam _ outTy) -> do
               reportErrorUnless (ReasonWrongFamily name 1 fam pos)
                                 (fam == typeFamily inRep1)
               reportErrorUnless (ReasonWrongFamily name 2 fam pos)
                                 (fam == typeFamily inRep2)
               reportErrorUnless (ReasonIncompatible name inRep1 inRep2 pos)
                                 (compatibleReps inRep1 inRep2)
             Nothing ->
               if isJust $ Map.lookup name llvmMapUnop
               then typeError (ReasonForeignArity name 3 2 pos)
               else typeError (ReasonBadForeign "llvm" name pos)
        [inRep,outRep] ->
          case Map.lookup name llvmMapUnop of
             Just (famIn,famOut) ->
               reportErrorUnless (ReasonWrongFamily name 1 famIn pos)
                                 (famIn == typeFamily inRep)
             Nothing ->
               if isJust $ Map.lookup name llvmMapBinop
               then typeError (ReasonForeignArity name 2 3 pos)
               else typeError (ReasonBadForeign "llvm" name pos)
        _ -> let arity = length argReps
             in if isJust $ Map.lookup name llvmMapBinop
                then typeError (ReasonForeignArity name arity 3 pos)
                else if isJust $ Map.lookup name llvmMapUnop
                then typeError (ReasonForeignArity name arity 2 pos)
                else typeError (ReasonBadForeign "llvm" name pos)
validateForeignCall "lpvm" name flags argReps stmt pos =
    checkLPVMArgs name flags argReps stmt pos
validateForeignCall lang name flags argReps stmt pos =
    typeError (ReasonForeignLanguage lang name pos)


-- | Are two types compatible for use as inputs to a binary LLVM op?
--   Used for type checking LLVM instructions.  LLVM code generation will inject
--   instructions to convert types or extend or truncate as necessary, so we can
--   be a bit forgiving here.
compatibleReps :: TypeRepresentation -> TypeRepresentation -> Bool
compatibleReps Pointer      Pointer      = True
compatibleReps Pointer      Bits{}       = True
compatibleReps Pointer      Signed{}     = True
compatibleReps Pointer      Floating{}   = False
compatibleReps Pointer      (Func _ _)   = True
compatibleReps Pointer      CPointer     = True
compatibleReps Bits{}       Pointer      = True
compatibleReps Bits{}       Bits{}       = True
compatibleReps Bits{}       Signed{}     = True
compatibleReps Bits{}       Floating{}   = False
compatibleReps Bits{}       Func{}       = False
compatibleReps Bits{}       CPointer     = True
compatibleReps Signed{}     Pointer      = True
compatibleReps Signed{}     Bits{}       = True
compatibleReps Signed{}     Signed{}     = True
compatibleReps Signed{}     Floating{}   = False
compatibleReps Signed{}     Func{}       = False
compatibleReps Signed{}     CPointer     = True
compatibleReps Floating{}   Pointer      = False
compatibleReps Floating{}   Bits{}       = False
compatibleReps Floating{}   Signed{}     = False
compatibleReps Floating{}   Floating{}   = True
compatibleReps Floating{}   Func{}       = False
compatibleReps Floating{}   CPointer     = False
compatibleReps Func{}       Pointer      = True
compatibleReps (Func i1 o1) (Func i2 o2) = sameLength i1 i2 && sameLength o1 o2 &&
                                           and (zipWith compatibleReps i1 i2) &&
                                           and (zipWith compatibleReps o1 o2)
compatibleReps Func{}       Bits{}       = False
compatibleReps Func{}       Signed{}     = False
compatibleReps Func{}       Floating{}   = False
compatibleReps Func{}       CPointer     = False
compatibleReps CPointer     Pointer      = True
compatibleReps CPointer     Bits{}       = True
compatibleReps CPointer     Signed{}     = True
compatibleReps CPointer     Floating{}   = False
compatibleReps CPointer     Func{}       = True
compatibleReps CPointer     CPointer     = True


-- | Check arg types of an LPVM instruction
checkLPVMArgs :: String -> [String] -> [TypeRepresentation] -> Stmt -> OptPos
              -> Typed ()
checkLPVMArgs "alloc" _ [sz,struct] stmt pos = do
    reportErrorUnless (ReasonForeignArgRep "alloc" 1 sz "integer" pos)
                      (integerTypeRep sz)
    reportErrorUnless (ReasonForeignArgRep "alloc" 2 struct "address" pos)
                      (struct == Pointer)
checkLPVMArgs "alloc" _ args stmt pos =
    typeError (ReasonForeignArity "alloc" (length args) 2 pos)
checkLPVMArgs "access" _ [struct,offset,size,startOffset,val] stmt pos = do
    reportErrorUnless (ReasonForeignArgRep "access" 1 struct "address" pos)
                      (struct == Pointer)
    reportErrorUnless (ReasonForeignArgRep "access" 2 offset "integer" pos)
                      (integerTypeRep offset)
    reportErrorUnless (ReasonForeignArgRep "access" 3 size "integer" pos)
                      (integerTypeRep size)
    reportErrorUnless (ReasonForeignArgRep "access" 4 startOffset "integer" pos)
                      (integerTypeRep startOffset)
checkLPVMArgs "access" _ args stmt pos =
    typeError (ReasonForeignArity "access" (length args) 5 pos)
checkLPVMArgs "mutate" _ [old,new,offset,destr,sz,start,val] stmt pos = do
    reportErrorUnless (ReasonForeignArgRep "mutate" 1 old "address" pos)
                      (old == Pointer)
    reportErrorUnless (ReasonForeignArgRep "mutate" 2 new "address" pos)
                      (new == Pointer)
    reportErrorUnless (ReasonForeignArgRep "mutate" 3 offset "integer" pos)
                      (integerTypeRep offset)
    reportErrorUnless (ReasonForeignArgRep "mutate" 4 destr "boolean" pos)
                      (integerTypeRep destr)
    reportErrorUnless (ReasonForeignArgRep "mutate" 5 sz "integer" pos)
                      (integerTypeRep sz)
    reportErrorUnless (ReasonForeignArgRep "mutate" 6 start "integer" pos)
                      (integerTypeRep start)
checkLPVMArgs "mutate" _ args stmt pos =
    typeError (ReasonForeignArity "mutate" (length args) 7 pos)
-- XXX do we still need a cast instruction?
checkLPVMArgs "cast" _ [old,new] stmt pos = return ()
checkLPVMArgs "cast" _ [] stmt pos = return ()
checkLPVMArgs "cast" _ args stmt pos =
    typeError (ReasonForeignArity "cast" (length args) 2 pos)
checkLPVMArgs "sizeof" _ [thing,sz] stmt pos =
    reportErrorUnless (ReasonForeignArgRep "sizeof" 1 sz "integer" pos)
                      (integerTypeRep sz)
checkLPVMArgs "sizeof" _ args stmt pos =
    typeError (ReasonForeignArity "sizeof" (length args) 2 pos)
checkLPVMArgs name _ args stmt pos =
    typeError (ReasonBadForeign "lpvm" name pos)

----------------------------------------------------------------
--                    Check that everything is typed
----------------------------------------------------------------

-- |Make sure all args and params in the specified proc def are typed.
checkProcDefFullytyped :: ProcDef -> Compiler ()
checkProcDefFullytyped def = do
    let name = procName def
    let pos = procPos def
    zipWithM_ (placedApplyM . checkParamTyped name)
       [1..] (procProtoParams $ procProto def)
    mapM_ (placedApply (checkStmtTyped name pos)) $
          procDefSrc $ procImpln def


procDefSrc :: ProcImpln -> [Placed Stmt]
procDefSrc (ProcDefSrc def) = def
procDefSrc ProcDefPrim{} = shouldnt "procDefSrc applied to ProcDefPrim"


checkParamTyped :: ProcName -> Int -> Param -> OptPos -> Compiler ()
checkParamTyped name num Param{paramName=pName,paramType=ty,paramFlow=flow} pos = do
    when (AnyType == ty) $
        reportUntyped name pos (" parameter " ++ show num)


checkStmtTyped :: ProcName -> OptPos -> Stmt -> OptPos -> Compiler ()
checkStmtTyped name pos (ProcCall (First pmod pname pid) _ _ args) ppos = do
    when (isNothing pid || List.null pmod) $
         shouldnt $ "Call to " ++ pname ++ showOptPos ppos ++
                  " left unresolved"
    mapM_ (checkArgTyped name pos pname ppos) $
          zip [1..] $ List.map content args
checkStmtTyped name pos (ProcCall (Higher fn) _ _ args) ppos = do
    mapM_ (checkArgTyped name pos (show $ content fn) ppos) $
          zip [0..] $ List.map content $ fn:args
checkStmtTyped name pos (ForeignCall _ pname _ args) ppos =
    mapM_ (checkArgTyped name pos pname ppos) $
          zip [1..] $ List.map content args
checkStmtTyped _ _ (TestBool _) _ = return ()
checkStmtTyped name pos (And stmts) _ppos =
    mapM_ (placedApply (checkStmtTyped name pos)) stmts
checkStmtTyped name pos stmt@(Or stmts _ _) _ppos = do
    -- exit vars are Nothing when both disjuncts are infinite loops, so don't report this:
    -- when (isNothing exitVars) $
    --      shouldnt $ "exit vars of disjunction undetermined: " ++ showStmt 4 stmt
    mapM_ (placedApply (checkStmtTyped name pos)) stmts
checkStmtTyped name pos (Not stmt) _ppos =
    placedApply (checkStmtTyped name pos) stmt
checkStmtTyped name pos
               stmt@(Cond tst thenstmts elsestmts _ _ _) _ppos = do
    -- exit vars are Nothing when both branches are infinite loops, so don't report this:
    -- when (isNothing exitVars) $
    --      shouldnt $ "exit vars of conditional undetermined: " ++ showStmt 4 stmt
    placedApply (checkStmtTyped name pos) tst
    mapM_ (placedApply (checkStmtTyped name pos)) thenstmts
    mapM_ (placedApply (checkStmtTyped name pos)) elsestmts
checkStmtTyped name pos stmt@(Loop stmts _ _) _ppos = do
    -- exit vars are Nothing for infinite loops, so don't report this:
    -- when (isNothing exitVars) $
    --      shouldnt $ "exit vars of loop undetermined: " ++ showStmt 4 stmt
    mapM_ (placedApply (checkStmtTyped name pos)) stmts
checkStmtTyped name pos (UseResources _ _ stmts) _ppos =
    mapM_ (placedApply (checkStmtTyped name pos)) stmts
checkStmtTyped name pos For{} ppos =
    shouldnt "For statement left by flattening"
checkStmtTyped name pos Case{} ppos =
    shouldnt "Case statement left by flattening"
checkStmtTyped _ _ Nop _ = return ()
checkStmtTyped _ _ Fail _ = return ()
checkStmtTyped _ _ Break _ = return ()
checkStmtTyped _ _ Next _ = return ()


checkArgTyped :: ProcName -> OptPos -> ProcName -> OptPos ->
                 (Int, Exp) -> Compiler ()
checkArgTyped callerName callerPos calleeName callPos (n,arg) =
    checkExpTyped callerName callerPos
                      ("in call to " ++ calleeName ++
                       showOptPos callPos ++
                       ", arg " ++ show n) arg


checkExpTyped :: ProcName -> OptPos -> String -> Exp ->
                 Compiler ()
checkExpTyped callerName callerPos msg (Typed expr ty _)
    | ty /= AnyType || expr == FailExpr = return ()
-- checkExpTyped callerName callerPos msg FailExpr = return ()
checkExpTyped callerName callerPos msg exp =
    reportUntyped callerName callerPos (msg ++ " " ++ show exp)


reportUntyped :: ProcName -> OptPos -> String -> Compiler ()
reportUntyped procname pos msg =
    liftIO $ putStrLn $ "Internal error: In " ++ procname ++
      showOptPos pos ++ ", " ++ msg ++ " left untyped"


--------------------------------------------------------------------------------
--                               Logging
--------------------------------------------------------------------------------

-- |Log a message, if we are logging type checker activity.
logTypes :: String -> Compiler ()
logTypes = logMsg Types


-- |Log a message, if we are logging type checker activity; used in Validator monad.
logValidator :: String -> Validator ()
logValidator = lift . logTypes


-- |Log a message, if we are logging type checker activity; used in Typed monad.
logTyped :: String -> Typed ()
logTyped = lift . logTypes


-- |Log a message including the current typing.
logTyping :: String -> Typed ()
logTyping prefix = do
    typing <- get
    logTyped $ prefix ++ show typing


-- |Like logTyped, but in the Moded monad
logModed :: String -> Moded ()
logModed = lift . logTyped


logAssigned :: String -> Moded ()
logAssigned prefix = do
    assigned <- get
    logModed $ prefix ++ show assigned


-- |Record a type error in the current typing.
modeError :: TypeError -> Moded ()
modeError = modeErrors . (:[])


-- |Record a list of type errors in the current typing.
modeErrors :: [TypeError] -> Moded ()
modeErrors = lift . typeErrors

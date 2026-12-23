/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:56:09 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.FreeImage
public import CatLib.CategoryTheory.Linear.FamilyEquivalence
public import CatLib.OperatorAlgebra.Subfactor.Index

/-! # The mixed bimodules induced from the even part -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits ModuleEilenbergWatts
open scoped CategoryTheory.Obj ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace LinearFamilyEquiv
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear k C] [MonoidalLinear k D] {I : Type*}

/-- Full faithfulness on the free modules, taking the tensorator into account. -/
def free (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
    (ff : F.FullyFaithful) (A : C) [MonObj A] (X : I → C) :
    LinearFamilyEquiv k (fun i => (rightModuleMonad A).free.obj (X i))
      (fun i => (rightModuleMonad (F.obj A)).free.obj (F.obj (X i))) := by
  have := RightModules.map_additive F A
  have := RightModules.map_linear F A k
  exact (map k _ (RightModules.mapAlgebra F A) (RightModules.mapAlgebraFullyFaithful F A ff)).trans
    (iso k (fun i => (RightModules.mapFreeIso F A (X i)).symm))

end LinearFamilyEquiv

namespace Subfactor
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

namespace Inclusion

instance res_linear : P.res.Linear ℂ where
  map_smul {X Y} f c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change algebraMap ℂ M c • (f.hom x : Y) = P.ι (algebraMap ℂ N c) • (f.hom x : Y)
    rw [show P.ι (algebraMap ℂ N c) = algebraMap ℂ M c from P.ι.commutes c]

/-- Tensor X on the right with the N–M bimodule M. In the functor
presentation X acts on the restricted regular M-module. -/
def induce (X : CentralBimodule ℂ N) : Mixed ℂ N M :=
  (FreeComparison.coefficient ℂ P.res).obj ((tensorFunctor ℂ N).obj X)

end Inclusion

namespace Basis
variable {P} (B : Basis P)
open FiniteDepth

def freeComparison {I : Type*} (X : I → RightExactEnd ℂ N) :
    letI : MonObj B.functor := FreeComparison.mon B.adjunction B.functor.property
    LinearFamilyEquiv ℂ (fun i => (rightModuleMonad B.functor).free.obj (X i))
      (fun i => (FreeComparison.coefficient ℂ P.res).obj (X i)) := by
  let Y : I → FreeComparison.Image ℂ P.res := X
  exact (LinearFamilyEquiv.map ℂ Y _ (FreeComparison.fullyFaithful B.adjunction
    B.functor.property)).symm.trans
    (LinearFamilyEquiv.map ℂ Y _ (FreeComparison.coefficientFullyFaithful ℂ P.res))

def compare {I : Type*} (X : I → CentralBimodule ℂ N) :
    letI := B.algebra
    LinearFamilyEquiv ℂ (fun i => (rightModuleMonad B.canonical).free.obj (X i))
      (fun i => P.induce (X i)) := by
  letI : MonObj B.functor := monadAlg B.adjunction B.functor.property
  let Y := fun i => (tensorFunctor ℂ N).obj (X i)
  let t := LinearFamilyEquiv.free ℂ (evaluation ℂ N)
    (evaluationFullyFaithful ℂ N) B.functor Y
  let e := LinearFamilyEquiv.iso ℂ (fun i =>
    (rightModuleMonad ((evaluation ℂ N).obj B.functor)).free.mapIso (coefficient (X i)))
  exact e.trans (t.symm.trans (B.freeComparison Y))

/-- Free modules in the additive envelope and induced mixed bimodules
have the same intertwiners, compatibly with their composition. -/
def envelopeComparison {I : Type*} (X : I → Part B.canonical) :
    letI := B.evenAlgebra
    LinearFamilyEquiv ℂ
      (fun i => (rightModuleMonad (tensorGenerator B.canonical)).free.obj
        ((Mat_.embedding (Part B.canonical)).obj (X i)))
      (fun i => P.induce (X i).obj) := by
  let := B.algebra
  let := basicAlg B.canonical
  let t := LinearFamilyEquiv.free ℂ (Mat_.embedding (Part B.canonical))
    (Functor.FullyFaithful.ofFullyFaithful _) (basic B.canonical) X
  let u := LinearFamilyEquiv.free ℂ (summand B.canonical).ι
    (summand B.canonical).fullyFaithfulι (basic B.canonical) X
  exact t.symm.trans (u.trans (B.compare fun i => (X i).obj))

end Basis
end Subfactor
end CatLib

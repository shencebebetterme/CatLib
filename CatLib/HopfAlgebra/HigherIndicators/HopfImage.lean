/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:19:32 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.FusionCategory.Grading.GeneratorIndex
public import CatLib.FusionRing.Grading.ReturnSpectrum
public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.HopfAlgebra.FiniteModuleRep.Fiber
public import CatLib.TensorCategory.Reconstruction.HopfAlgebra

/-! # Hopf quotients cut out by closed sets of simple modules -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Limits Coalgebra FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H
variable [Fintype (SimpleClass (FiniteModuleRep k H))]
variable (S : ClosedSimpleClasses k (FiniteModuleRep k H))
local instance : FusionCategory k S.Category := S.fusionCategory
local instance : PreservesFiniteLimits S.property.ι := S.exactInclusion.1
local instance : PreservesFiniteColimits S.property.ι := S.exactInclusion.2

abbrev fiber := S.property.ι ⋙ FiniteModuleRep.forget k H
abbrev image := End (fiber k S)
local notation "F" => fiber k S
local notation "E" => image k S

theorem fiber_exact : IsFiberFunctor k (F) where
  faithful := inferInstance
  linear := inferInstance
  preservesFiniteLimits := inferInstance
  preservesFiniteColimits := inferInstance
  finite X := X.obj.finite

instance hopf : HopfAlgebra k (E) := FiberEnd.hopfOfFiberFunctor k (F) (fiber_exact k S)
instance finite : FiniteDimensional k (E) := FiberEnd.finite_of_fiberFunctor k (F) (fiber_exact k S)

def restrict : H →ₐ[k] (E) :=
  let r : End (FiniteModuleRep.forget k H) →ₐ[k] (E) := {
    __ := ((Functor.whiskeringLeft S.Category (C) (ModuleCat k)).obj S.property.ι).mapEnd _
    map_zero' := rfl
    map_add' _ _ := rfl
    commutes' c := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]; rfl }
  r.comp (endAlgEquiv k H).toAlgHom

theorem counit_restrict (h : H) : counit (R := k) (restrict k S h) = counit (R := k) h := by
  change (FiniteModuleRep.unit k H).ρ h (1 : k) = _
  rw [unit_ρ_apply,mul_one]

theorem comul_restrict (h : H) :
    comul (R := k) (restrict k S h) =
    TensorProduct.map (restrict k S).toLinearMap (restrict k S).toLinearMap (comul (R := k) h) := by
  let := (fiber_exact k S).finite
  refine FiberEnd.tensor₂_ext k (F) fun X Y x y => ?_
  refine (FiberEnd.comul_apply k (F) (restrict k S h) (X := X) (Y := Y) x y).trans ?_
  rw [TensorProduct.map_map]
  exact tensor_ρ_apply_tmul X.obj Y.obj h x y

def quotient : H →ₐc[k] (E) :=
  BialgHom.ofAlgHom (restrict k S) (AlgHom.ext (counit_restrict k S))
    (AlgHom.ext fun h => (comul_restrict k S h).symm)

theorem quotient_apply (h : H) (X : S.Category) :
    ((quotient k S h).asHom.app X).hom = X.obj.ρ h := rfl

theorem quotient_surjective : Function.Surjective (quotient k S) := by
  intro a
  let G := FiniteModuleRep.forget k H
  let v (i : SimpleClass (C)) : G.obj i.rep ⟶ G.obj i.rep :=
    if h : S.property i.rep then a.asHom.app ⟨i.rep,h⟩ else 0
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed (C) k)
    (semisimpleModules k H) G G
  let t := e.symm v
  have eq (i) : t.app i.rep = v i := congrFun (e.apply_symm_apply v) i
  refine ⟨(endAlgEquiv k H).symm (End.of t),?_⟩
  apply End.ext
  apply NatTrans.ext
  funext X
  change (endAlgEquiv k H ((endAlgEquiv k H).symm (End.of t))).asHom.app X.obj = _
  rw [AlgEquiv.apply_symm_apply]
  change t.app X.obj = a.asHom.app X
  apply Semisimple.map_ext_simple G (semisimpleModules k H X.obj)
  intro i f
  by_cases z : f = 0
  · simp [z]
  have hi := (S.simple_rep i).mpr (X.property i ⟨f,z⟩)
  rw [t.naturality,eq,show v i = _ from dite_eq_left hi]
  exact (a.asHom.naturality (S.property.homMk (X := ⟨i.rep,hi⟩) (Y := X) f)).symm

end CatLib.HopfImage

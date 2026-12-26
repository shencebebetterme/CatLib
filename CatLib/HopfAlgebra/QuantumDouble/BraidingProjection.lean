/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:43:58 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Coproduct

/-! # A Hopf projection of the double from any braiding

Restrict the reconstructed endomorphisms along the canonical functor
from a braided module category into its center. This works equally
well for the reverse braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory MonoidalCategory FiniteModuleRep Coalgebra
open scoped TensorProduct ModuleCat RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
local notation "L" => regular k H
local notation "D" => reconstructed k H
local notation "U" => fiber k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid centerRigid repFiniteTensor centerFiniteTensor
variable [BraidedCategory (FiniteModuleRep k H)]
local notation "G" => Center.ofBraided (C)
local notation "Z" => CategoryTheory.Functor.obj (G) (L)

/-- Restriction of natural endomorphisms, followed by evaluation in the
original Hopf algebra. -/
def braidingProjection : D →ₐ[k] H :=
  let r : (D) →ₐ[k] End (FiniteModuleRep.forget k H) := {
    __ := ((Functor.whiskeringLeft (C) (Center (C)) (ModuleCat k)).obj (G)).mapEnd (U)
    map_zero' := rfl
    map_add' _ _ := rfl
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      rfl }
  (endAlgEquiv k H).symm.toAlgHom.comp r

local notation "P" => braidingProjection k H
theorem braidingProjection_action (a : D) (X : C) (x : X.V) :
    X.ρ (P a) x = (a.asHom.app ((G).obj X)).hom x := by
  refine (endAlgEquiv_apply k H (P a) X x).symm.trans ?_
  unfold braidingProjection
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

theorem braidingProjection_apply (a : D) : P a = (a.asHom.app (Z)).hom (1 : H) := by
  refine Eq.trans ?_ (braidingProjection_action k H a (L) (1 : H))
  rw [regular_ρ_apply, mul_one]

@[simp] theorem braidingProjection_ofAlgebra (h : H) : P (ofAlgebra k H h) = h := by
  rw [braidingProjection_apply, ofAlgebra_apply]
  exact mul_one h

theorem braidingProjection_counit (a : D) :
    counit (R := k) (P a) = counit (R := k) a := by
  have e := braidingProjection_action k H a (FiniteModuleRep.unit k H) (1 : k)
  rw [unit_ρ_apply, mul_one] at e
  refine e.trans ?_
  exact (congrArg (fun f => ModuleCat.Hom.hom f (1 : k))
    (a.asHom.naturality (Functor.LaxMonoidal.ε (G)))).trans rfl

theorem braidingProjection_comul (a : D) :
    TensorProduct.map (P).toLinearMap (P).toLinearMap (comul (R := k) a) =
      comul (R := k) (P a) := by
  let := (isFiberFunctor k H).finite
  have eh : (P).toLinearMap = endEvaluation (U) (Z) (1 : H) :=
    LinearMap.ext (braidingProjection_apply k H)
  rw [eh]
  refine (FiberEnd.comul_apply k (U) a (X := Z) (Y := Z) (1 : H) (1 : H)).trans ?_
  have n := congrArg (fun f => ModuleCat.Hom.hom f ((1 : H) ⊗ₜ[k] (1 : H)))
    (a.asHom.naturality (Functor.LaxMonoidal.μ (G) (L) (L)))
  refine n.symm.trans ((braidingProjection_action k H a (tensor (L) (L)) _).symm.trans ?_)
  have ev : (L).eval (1 : H) = LinearMap.id (R := k) (M := H) :=
    LinearMap.ext fun h => mul_one h
  rw [tensor_ρ_apply_tmul, ev, TensorProduct.map_id]
  rfl

def braidingRetraction : D →ₐc[k] H :=
  BialgHom.ofAlgHom (P) (AlgHom.ext (braidingProjection_counit k H))
    (AlgHom.ext (braidingProjection_comul k H))

@[simp] theorem braidingRetraction_apply (a : D) :
    braidingRetraction k H a = P a := rfl

end CatLib.QuantumDouble

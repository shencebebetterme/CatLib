/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:21:03 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Infinitesimal classes and the fibre at the identity -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Cosimplicial Cosimplicial.Tangent TensorNerve
variable (R : Type*) [CommRing R] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [Preadditive D] [Linear R D]
  [MonoidalPreadditive D] [MonoidalLinear R D] (F : C ⥤ D) [F.Monoidal]

example (m : ℕ) :
    Space (powerAlgebra F R) m ≃ₗ[R] H (powerAlgebra F R) (m+1) := linearEquiv _ _

example : H (powerAlgebra F R) 1 ≃ Fibre (one_commutative F R) (Nat.zero_le 1) :=
  fullEquiv _ _ (by decide)

example : Quotient (orbitSetoid (one_commutative F R) (le_refl 1)) ≃
    Fibre (one_commutative F R) (le_refl 1) := fibreEquiv _ _

example [Preadditive C] [Linear R C] [MonoidalPreadditive C] [MonoidalLinear R C] :
    H (powerAlgebra (𝟭 C) R) 2 ≃ Fibre (two_commutative R C) (show 1 ≤ 2 by decide) :=
  fullEquiv _ _ (by decide)

#print axioms Cosimplicial.Tangent.complex
#print axioms Cosimplicial.Tangent.d_apply
#print axioms Cosimplicial.Tangent.d_d
#print axioms Cosimplicial.Tangent.H
#print axioms Cosimplicial.Tangent.cls_eq
#print axioms Cosimplicial.Tangent.d_eq
#print axioms Cosimplicial.Tangent.dual
#print axioms Cosimplicial.Tangent.extend
#print axioms Cosimplicial.Tangent.extend_commutative
#print axioms Cosimplicial.Tangent.reduce
#print axioms Cosimplicial.Tangent.lift
#print axioms Cosimplicial.Tangent.scale
#print axioms Cosimplicial.Tangent.exp
#print axioms Cosimplicial.Tangent.exp_add
#print axioms Cosimplicial.Tangent.map_exp
#print axioms Cosimplicial.Tangent.factor
#print axioms Cosimplicial.Tangent.conjugate
#print axioms Cosimplicial.Tangent.cycle_exp
#print axioms Cosimplicial.Tangent.cocycleEquiv
#print axioms Cosimplicial.Tangent.based_iff
#print axioms Cosimplicial.Tangent.based_iff_printed
#print axioms Cosimplicial.Tangent.tangentClass_eq
#print axioms Cosimplicial.Tangent.Space
#print axioms Cosimplicial.Tangent.linearEquiv
#print axioms Cosimplicial.Tangent.linearEquiv_exp
#print axioms Cosimplicial.Tangent.multiply_val
#print axioms Cosimplicial.Tangent.of_add
#print axioms Cosimplicial.Tangent.of_smul
#print axioms TensorDeformation.classEquiv
#print axioms AssociatorDeformation.classEquiv
#print axioms Cosimplicial.Tangent.Stabilizer
#print axioms Cosimplicial.Tangent.act_by_lift
#print axioms Cosimplicial.Tangent.onCycles
#print axioms Cosimplicial.Tangent.adjoint_d
#print axioms Cosimplicial.Tangent.residual
#print axioms Cosimplicial.Tangent.residual_cls
#print axioms Cosimplicial.Tangent.gauge_iff_orbit
#print axioms Cosimplicial.Tangent.reduction
#print axioms Cosimplicial.Tangent.Fibre
#print axioms Cosimplicial.Tangent.compare_cls
#print axioms Cosimplicial.Tangent.compare_surjective
#print axioms Cosimplicial.Tangent.compare_eq
#print axioms Cosimplicial.Tangent.fibreEquiv
#print axioms Cosimplicial.Tangent.compare_bijective_iff
#print axioms Cosimplicial.Tangent.residual_trivial
#print axioms Cosimplicial.Tangent.fullEquiv

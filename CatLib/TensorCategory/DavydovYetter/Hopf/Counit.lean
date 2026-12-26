/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:44:40 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Coregular
public import Mathlib.LinearAlgebra.Contraction

/-! # The two contractions of the coregular crossing

Equivariance followed by evaluation at one gives a convolution
equation. Cancelling the identity map against the antipode computes
the crossing without choosing a basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open Module QuantumDouble WithConv HopfAlgebra
open scoped RingTheory.LinearMap
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local notation "J" => 𝟙_ (RelativeCenter (forgetFinite k H))
local notation "D" => Module.Dual k H
local notation "Q" => coregular k H
local notation "I" => toConv (LinearMap.id : H →ₗ[k] H)
local notation "S" => toConv (antipode k (A := H))

/-- Regard the output of the crossing as a function into the regular module. -/
def evaluate : H ⊗[k] (D) →ₗ[k] WithConv (H →ₗ[k] H) :=
  (WithConv.linearEquiv k (H →ₗ[k] H)).symm.toLinearMap ∘ₗ dualTensorHom k H H ∘ₗ
    (TensorProduct.comm k H (D)).toLinearMap

omit [FiniteDimensional k H] in
theorem evaluate_tmul (x : H) (g : D) (h : H) :
    (evaluate k H (x ⊗ₜ[k] g)).ofConv h = g h • x := rfl

/-- Contracting the diagonal action on the output of the crossing. -/
theorem eval_output (t : H ⊗[k] (D)) (h : H) :
    finiteRational.contract H (Dual.eval k H 1) ((tensor (L) (Q).1).ρ h t) =
      ((I) * evaluate k H t).ofConv h := by
  induction t with
  | add u v hu hv =>
    rw [map_add, map_add, map_add, mul_add, hu, hv]
    rfl
  | tmul x g =>
    rw [tensor_ρ_apply_tmul, LinearMap.convMul_apply]
    generalize comul (R := k) h = t
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul b c =>
      change g (1 * c) • (b * x) = b * (g c • x)
      rw [one_mul, mul_smul_comm]

/-- The scalar-valued function with values in the scalar subalgebra. -/
def scalar (g : D) : WithConv (H →ₗ[k] H) := toConv (Algebra.linearMap k H ∘ₗ g)

/-- Contracting the diagonal action on the input of the crossing. -/
theorem eval_input (g : D) (h : H) :
    finiteRational.contract H (Dual.eval k H 1)
      (((Q).2.β (L)).hom.hom.hom ((tensor (Q).1 (L)).ρ h (g ⊗ₜ[k] (1 : H)))) =
        (scalar k H g * (I)).ofConv h := by
  rw [tensor_ρ_apply_tmul, LinearMap.convMul_apply]
  generalize comul (R := k) h = t
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul b c =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    refine (coregular_counit k H (L) ((Q).1.ρ b g) ((L).ρ c (1 : H))).trans ?_
    change g (1 * b) • (c * 1) = algebraMap k H (g b) * c
    rw [one_mul, mul_one, Algebra.smul_def]

/-- The regular-module crossing satisfies the convolution formula (4.25). -/
theorem coaction_convolution (g : D) :
    evaluate k H (QuantumDouble.coaction k H (Q) g) = (S) * scalar k H g * (I) := by
  have e : (I) * evaluate k H (QuantumDouble.coaction k H (Q) g) = scalar k H g * (I) := by
    apply WithConv.ext
    apply LinearMap.ext
    intro h
    rw [← eval_input, ← eval_output]
    exact congrArg (finiteRational.contract H (Dual.eval k H 1))
      (((Q).2.β (L)).hom.comm h (g ⊗ₜ[k] (1 : H))).symm
  rw [mul_assoc, ← e, ← mul_assoc, show (S) * (I) = 1 from LinearMap.antipode_mul_id, one_mul]

end CatLib.DavydovYetter.Hopf

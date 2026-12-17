/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:27:46 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.CrossRelation
public import CatLib.HopfAlgebra.QuantumDouble.NormalForm
public import CatLib.HopfAlgebra.QuantumDouble.Antipode

/-! # Sweedler formulas for the double (EGNO 7.14.5 and 7.14.8)

These formulas take arbitrary finite presentations of the coproduct and
its iterate. In particular there is no basis or special choice of summands
in the normal form of a product.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory WithConv Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)
attribute [local instance] dualCopHopfAlgebra

variable {ι : Type*} {κ : ι → Type*}

/-- The reversed coproduct on the dual evaluates on x ⊗ y by evaluation at yx. -/
theorem dual_repr_apply (φ : D) (r : Coalgebra.Repr k φ ι) (x y : H) :
    ∑ i ∈ r.index, (r.left i).ofConv x * (r.right i).ofConv y = φ.ofConv (y * x) := by
  rw [← dualCopComul_apply k H φ x y, ← dualCop_comul, ← r.eq]
  simp only [map_sum, LinearMap.sum_apply, dualPair_tmul]

/-- The functional appearing in (7.46) is
∑ ⟨f₁,S⁻¹(a)⟩ ⟨f₃,c⟩ f₂ for the coopposite dual coproduct. -/
theorem translateDual_eq_sum (φ : D) (r : Coalgebra.Repr k φ ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) (a c : H) :
    translateDual k H φ a c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      (((s i).left j).ofConv (S⁻ a) * (r.right i).ofConv c) • (s i).right j := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  let e := Module.Dual.eval k H x ∘ₗ (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap
  change φ.ofConv (c * x * S⁻ a) = e _
  rw [mul_assoc, ← dual_repr_apply k H φ r (x * S⁻ a) c, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dual_repr_apply k H _ (s i) (S⁻ a) x, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_right_comm _ _ _

/-- Product of two ordered elementary tensors, equation (7.47).
The sums over the outer dual legs are written as translation of φ. -/
theorem ordered_mul (a : H) (φ : D) (b : H) (ψ : D) (r : Coalgebra.Repr k b ι)
    (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    ordered k H (a ⊗ₜ[k] φ) * ordered k H (b ⊗ₜ[k] ψ) =
      ordered k H (∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (a * (s i).right j) ⊗ₜ[k] (translateDual k H φ ((s i).left j) (r.right i) * ψ)) := by
  rw [ordered_eq_mul, ordered_eq_mul, mul_assoc, ← mul_assoc (ofDual k H φ),
    cross_relation_repr k H φ b r s]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ordered_eq_mul, map_mul, mul_assoc]

end CatLib.QuantumDouble

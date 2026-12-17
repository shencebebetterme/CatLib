/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:23:17 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalRBasis
public import CatLib.HopfAlgebra.QuantumDouble.Presentation

/-! # How the R-matrix forces the double cross relation

Applying the intertwiner identity to the ordinary Hopf subalgebra, then
cancelling the first coproduct leg with the inverse antipode, determines
the mixed product. The other two R-matrix axioms are unnecessary here.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module WithConv Coalgebra HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
variable {B : Type v} [Ring B] [Algebra k B] (i : H →ₐ[k] B)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)

private theorem reversed_cancellation {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    ∑ n ∈ r.index, r.right n * S⁻ (r.left n) = counit (R := k) x • (1 : H) := by
  apply (finite_antipode_bijective k H).1
  simp only [map_sum, antipode_mul_antidistrib, HasBijectiveAntipode.antipode_inverse,
    map_smul, antipode_one]
  exact sum_mul_antipode_eq_smul r

/-- The shared last multiplication in the two expansions, on a triple tensor. -/
private def strip (L : H ⊗[k] H →ₗ[k] B ⊗[k] B) :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] B ⊗[k] B :=
  LinearMap.mul' k _ ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ TensorProduct.map
    ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).toLinearMap ∘ₗ
      i.toLinearMap ∘ₗ S⁻.toLinearMap) L

private theorem strip_apply (L : H ⊗[k] H →ₗ[k] B ⊗[k] B) (a b c : H) :
    strip k H i L (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = L (b ⊗ₜ[k] c) * (i (S⁻ a) ⊗ₜ[k] 1) := rfl

/-- The tensor identity before pairing the first factor with a dual vector. -/
theorem canonical_intertwiner_expansion (R : B ⊗[k] B)
    (intertwines : ∀ a : H, R * Algebra.TensorProduct.map i i (comul a) =
      Algebra.TensorProduct.map i i (TensorProduct.comm k H H (comul a)) * R)
    (x : H) {ι : Type*} {κ : ι → Type*} (r : Coalgebra.Repr k x ι)
    (s : ∀ n, Coalgebra.Repr k (r.left n) (κ n)) :
    R * (1 ⊗ₜ[k] i x) = ∑ n ∈ r.index, ∑ m ∈ (s n).index,
      ((i (r.right n) ⊗ₜ[k] i ((s n).right m)) * R) *
        (i (S⁻ ((s n).left m)) ⊗ₜ[k] 1) := by
  let t n := ℛ k (r.right n)
  let T := (Algebra.TensorProduct.map i i).toLinearMap
  let L := LinearMap.mulLeft k R ∘ₗ T
  let N := LinearMap.mulRight k R ∘ₗ T ∘ₗ (TensorProduct.comm k H H).toLinearMap
  have changeSide (P : H ⊗[k] H →ₗ[k] B ⊗[k] B) := congrArg (strip k H i P)
    (sum_tmul_tmul_eq r s t)
  have expand (P : H ⊗[k] H →ₗ[k] B ⊗[k] B) :
      ∑ n ∈ r.index, ∑ m ∈ (s n).index,
        P ((s n).right m ⊗ₜ[k] r.right n) * (i (S⁻ ((s n).left m)) ⊗ₜ[k] 1) =
      ∑ n ∈ r.index, P (comul (r.right n)) * (i (S⁻ (r.left n)) ⊗ₜ[k] 1) := by
    have eq := changeSide P
    simp only [map_sum, strip_apply] at eq
    simpa only [← (t _).eq, map_sum, Finset.sum_mul] using eq
  have cancel (n : ι) :
      ∑ m ∈ (s n).index, L ((s n).right m ⊗ₜ[k] r.right n) *
        (i (S⁻ ((s n).left m)) ⊗ₜ[k] 1) =
      R * (1 ⊗ₜ[k] i (counit (R := k) (r.left n) • r.right n)) := by
    change ∑ m ∈ (s n).index, R * (i ((s n).right m) ⊗ₜ[k] i (r.right n)) * _ = _
    simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul,
      ← Finset.mul_sum, ← TensorProduct.sum_tmul, ← map_sum, reversed_cancellation,
      map_smul, map_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  calc
    _ = ∑ n ∈ r.index, ∑ m ∈ (s n).index, L ((s n).right m ⊗ₜ[k] r.right n) *
        (i (S⁻ ((s n).left m)) ⊗ₜ[k] 1) := by
      have e := congrArg (TensorProduct.lid k H) (sum_counit_tmul_eq r)
      simp only [map_sum, TensorProduct.lid_tmul, one_smul] at e
      simp only [cancel, ← Finset.mul_sum, ← TensorProduct.tmul_sum, ← map_sum, e]
    _ = _ := (expand L).trans ((Finset.sum_congr rfl fun n _ =>
        congrArg (· * (i (S⁻ (r.left n)) ⊗ₜ[k] (1 : B))) (intertwines _)).trans (expand N).symm)

end CatLib.QuantumDouble

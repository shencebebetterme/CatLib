/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:46:22 +08:00
-/
module

public import CatLib.Modular.GaloisPermutation
public import CatLib.NumberTheory.DNumberField

/-! # Galois ratios of dimensions of modular data

The signed Galois permutation identifies the ratio of two conjugate
normalizations with a signed vacuum entry. Applying the same symmetry
at the inverse image of the vacuum expresses each dimension ratio as
a product of algebraic integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
set_option backward.isDefEq.respectTransparency false
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] (D : ModularDatum k I)
local notation "o" => D.vacuum
local notation "d" => D.S D.vacuum

theorem dimension_integral (i : I) : IsIntegral ℤ (d i) := by
  have h := D.normalizedEntry_isIntegral i o
  rwa [D.dim_vacuum, div_one, D.symmetric.apply o i] at h

/-- The normalization and every simple dimension have integral ratios
with their Galois conjugates. -/
theorem integral_dimension_ratios {δ : k} (hδ : δ ^ 2 = ∑ a, d a ^ 2) (σ : k ≃+* k) :
    IsIntegral ℤ (δ / σ δ) ∧ ∀ i, IsIntegral ℤ (d i / σ (d i)) := by
  have nz : δ ≠ 0 := by
    intro e
    have h := D.globalDimension_mul_inverseVacuum
    rw [← hδ, e] at h
    simp at h
  obtain ⟨π, ε, signs, action⟩ := D.galois_signed_permutation hδ σ
  have sign (i : I) : IsIntegral ℤ (ε i) := by
    rcases signs i with h|h
    · rw [h]; exact isIntegral_one
    · rw [h]; exact isIntegral_one.neg
  have norm : IsIntegral ℤ (δ / σ δ) := by
    have e := action o o
    rw [D.dim_vacuum, map_div₀, map_one] at e
    have eq : δ / σ δ = ε o * d (π o) := by
      rw [show δ / σ δ = (1 / σ δ) * δ by ring, e, mul_assoc, div_mul_cancel₀ _ nz]
    rw [eq]
    exact (sign _).mul (D.dimension_integral _)
  refine ⟨norm, fun i => ?_⟩
  let j := π.symm o
  have move : σ (D.S j i / δ) = ε j * (d i / δ) := by
    rw [D.symmetric.apply i j, action, show π j = o from π.apply_symm_apply _,
      D.symmetric.apply o i]
  have e : d i / σ (d i) = ε j * (δ / σ δ) * σ (D.S j i / d i) := by
    calc
      _ = ε j * (δ / σ (d i)) * σ (D.S j i / δ) := by
        rw [move]
        rcases signs j with h|h <;> rw [h] <;> field_simp
      _ = _ := by rw [map_div₀, map_div₀]; ring
  rw [e]
  exact ((sign _).mul norm).mul ((D.normalizedEntry_isIntegral j i).map σ.toRingHom.toIntAlgHom)

variable [CharZero k]

/-- Every square root of the global dimension of a modular datum is a d-number. -/
theorem normalization_isDNumber {δ : k} (hδ : δ ^ 2 = ∑ a, d a ^ 2) : IsDNumberIn δ := by
  have h : IsIntegral ℤ (δ ^ 2) := hδ.symm ▸
    IsIntegral.sum _ (fun i _ => (D.dimension_integral i).pow 2)
  exact isDNumberIn_of_integral_ratios (h.of_pow (by decide : 0 < 2))
    (fun σ => (D.integral_dimension_ratios hδ σ.toRingEquiv).1)

/-- Simple dimensions of modular data over algebraically closed fields
are d-numbers. No choice of normalization occurs in the conclusion. -/
theorem dimension_isDNumber [IsAlgClosed k] (i : I) : IsDNumberIn (d i) := by
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (∑ a, d a ^ 2) (by decide : 0 < 2)
  exact isDNumberIn_of_integral_ratios (D.dimension_integral i)
    fun σ => (D.integral_dimension_ratios hδ σ.toRingEquiv).2 i

end CatLib.ModularDatum

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Cubic.CyclotomicAverages

/-! # Cubic Galois averaging on the signed sphericalization

The signed quotient has integer fusion coefficients. Its characters have the
same orthogonality as the unsigned ones. The two unit lifts contribute
one each to the even indicator average after their opposite signs are included.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankThree

open Matrix IntermediateField
open scoped Matrix IntermediateField

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- The algebraic identities for the three chosen signed lifts. -/
structure SignedCharacter (k l m n : ℤ) (a : Fin 3 → Ω) : Prop where
  unit : a 0 = 1
  xx : a 1 ^ 2 = 1 + m*a 1 + k*a 2
  yy : a 2 ^ 2 = 1 + l*a 1 + n*a 2
  xy : a 1*a 2 = k*a 1 + l*a 2

private theorem SignedCharacter.map {k l m n : ℤ} {a : Fin 3 → Ω}
    (ha : SignedCharacter k l m n a) (τ : Ω ≃ₐ[ℚ] Ω) : SignedCharacter k l m n (τ ∘ a) := by
  have eq {x y : Ω} (h : x = y) := congrArg τ h
  exact ⟨by simpa using eq ha.unit, by simpa using eq ha.xx, by simpa using eq ha.yy, by simpa using eq ha.xy⟩

/-- Simultaneous cubic averaging of the signed characters. The three
coordinate sums are 1, 0, 0. -/
theorem SignedCharacter.cubic_columns {k l m n : ℤ} {a : Fin 3 → Ω}
    (ha : SignedCharacter k l m n a) (hd : a ⬝ᵥ a ≠ 0)
    (L : IntermediateField ℚ Ω) (gen : L = IntermediateField.adjoin ℚ (Set.range a))
    (σ : Fin 3 ≃ (L →ₐ[ℚ] Ω)) (τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω))
    (hτ : ∀ i (x : L), τ i x = σ i x) (j : Fin 3) :
    (∑ i, τ i (a j / (a ⬝ᵥ a))) = if j = 0 then 1 else 0 := by
  apply Parameters.weighted_columns_of_orthogonality ha.unit τ hd
  intro i u h
  have hi := ha.map (τ i)
  have hu := ha.map (τ u)
  apply Parameters.rankThreeCharacter_orthogonal hi.unit hi.xx hi.yy hi.xy hu.unit hu.xx hu.yy hu.xy
  intro eq
  apply h (σ.injective ?_)
  apply algHom_ext_of_eq_adjoin ℚ gen
  rintro x ⟨v,rfl⟩
  let t : L := ⟨a v, gen.ge (subset_adjoin _ _ ⟨v,rfl⟩)⟩
  exact (hτ i t).symm.trans ((congrFun eq v).trans (hτ u t))

/-- Average with prescribed lifts. The unit and the sign object have opposite
even indicators; contributions from the other four simples cancel. -/
theorem SignedCharacter.average_indicator_pair {k l m n : ℤ} {a : Fin 3 → Ω}
    (ha : SignedCharacter k l m n a) (hd : a ⬝ᵥ a ≠ 0)
    (L : IntermediateField ℚ Ω) (gen : L = IntermediateField.adjoin ℚ (Set.range a))
    (σ : Fin 3 ≃ (L →ₐ[ℚ] Ω)) (τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω)) (hτ : ∀ i (x : L), τ i x = σ i x)
    (v : Bool → Fin 3 → Ω) (fixed : ∀ i b j, τ i (v b j) = v b j)
    (unit : v false 0 = 1 ∧ v true 0 = -1) :
    ∑ i, τ i ((∑ j, (a j / (a ⬝ᵥ a)) * (v false j - v true j)) / 2) = 1 := by
  simp_rw [map_div₀, map_ofNat, map_sum, map_mul, map_sub, fixed]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ha.cubic_columns hd L gen σ τ hτ]
  simp [unit.1, unit.2]

/-- In the sphericalization, the signed indicators enter as half the
difference between the positive and negative lifts. This gives all six
averaged moments from the indicator field and the two unit signs. -/
theorem SignedCharacter.even_indicator_averages [Normal ℚ Ω] [IsAlgClosed Ω]
    {k l m n : ℤ} {a : Fin 3 → Ω} (ha : SignedCharacter k l m n a)
    (hd : a ⬝ᵥ a ≠ 0)
    (degree : Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range a)) = 3)
    (ν : ℕ → Bool → Fin 3 → Ω)
    (hν : ∀ r, 1 ≤ r → r ≤ 6 → ∀ b j, ν r b j ∈ indicatorField Ω r)
    (hu : ∀ r, 1 ≤ r → r ≤ 6 → ν r false 0 = 1 ∧ ν r true 0 = -1) :
    ∃ τ : Fin 3 → (Ω ≃ₐ[ℚ] Ω), ∀ r, 1 ≤ r → r ≤ 6 →
      ∑ i, τ i ((∑ j, (a j / (a ⬝ᵥ a)) * (ν r false j - ν r true j)) / 2) = 1 := by
  let L := IntermediateField.adjoin ℚ (Set.range a)
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 120
  obtain ⟨σ,τ,hτ,hfix⟩ := three_cubic_lifts L degree hζ
  refine ⟨τ,fun r hr hr' => ?_⟩
  exact ha.average_indicator_pair hd L rfl σ τ hτ (ν r)
    (fun i b j => hfix i r hr hr' ⟨_,hν r hr hr' b j⟩) (hu r hr hr')

end CatLib.RankThree

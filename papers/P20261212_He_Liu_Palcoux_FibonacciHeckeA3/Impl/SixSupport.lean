/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.PivotGrams

/-! # Support of the restriction matrix in Proposition 10.1, case (0,3)

Write `Lᵢ` for the restriction row of label `i` with the unit column removed.
Instead of recovering the entire change of coordinates, we use one relation
`∑ i, Lᵢ + 3L₄ = 38L₉ + 32L₁₅`. Thus every simple occurring in any nonunit
column occurs in one of the two rows on the right.
-/

@[expose] public section
namespace CatLib.MoritaClassification
open Finset CategoryTheory
open scoped goldenRatio Classical

private def weight (i : Fin 29) : ℤ :=
  1 + (if i = 4 then 3 else 0) - (if i = 9 then 38 else 0) - (if i = 15 then 32 else 0)

private theorem scaled_relation (k : Fin 7) (hk : candidate 0 3 (twistOne k) ≠ 0) :
    ∑ i, (weight i : ℝ) * scaledS i k = 13 * scaledS 0 k := by
  have cert : ∀ l, candidate 0 3 (twistOne l) ≠ 0 →
      (∑ i, weight i * (scaledSKey i l).1) = 13 * (scaledSKey 0 l).1 ∧
      (∑ i, weight i * (scaledSKey i l).2) = 13 * (scaledSKey 0 l).2 := by
    decide +kernel
  obtain ⟨u,v⟩ := cert k hk
  have a := congrArg (Int.cast : ℤ → ℝ) u
  have b := congrArg (Int.cast : ℤ → ℝ) v
  push_cast at a b
  simp only [scaledS, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, a, b]

private theorem zero_column_ne (k : Fin 7) : scaledS 0 k ≠ 0 := by
  intro h
  have nz : ∀ l, (scaledSKey 0 l).1 ≠ 0 := by decide +kernel
  exact nz k (GoldenRatio.coeff (a := (scaledSKey 0 k).1) (b := (scaledSKey 0 k).2)
    (c := 0) (d := 0) (by simpa [scaledS] using h)).1

private theorem gram_relation (j : Fin 29) :
    ∑ i, (weight i : ℝ) * residualGram (candidate 0 3) i j = 0 := by
  let m := candidate 0 3
  have fixed : IsFixed m := candidate_fixed (by decide) (by decide)
  have mass : ∑ i, (weight i : ℝ) * (m i : ℝ) = 13 := by
    exact_mod_cast (show ∑ i, weight i * (candidate 0 3 i : ℤ) = 13 by decide +kernel)
  have entry (k : Fin 7) : (∑ i, (weight i : ℝ) *
      (scaledS i k * scaledS j k * (60 / scaledS 0 k) * m (twistOne k))) =
      (13*60 : ℝ) * (scaledS j k * m (twistOne k)) := by
    by_cases h : m (twistOne k) = 0
    · simp [h]
    simp only [← mul_assoc, ← sum_mul]
    rw [scaled_relation k h]
    have nz := zero_column_ne k
    field_simp
  change ∑ i, (weight i : ℝ) * residualGram m i j = 0
  simp only [residualGram, mul_sub, ← mul_div_assoc, mul_sum, sum_sub_distrib,
    ← sum_div, ← mul_assoc, ← sum_mul]
  rw [sum_comm, mass]
  simp_rw [show ∀ k, (∑ i, (weight i : ℝ) * scaledS i k * scaledS j k *
    60 / scaledS 0 k * m (twistOne k)) = 13 * 60 * (scaledS j k * m (twistOne k)) by
      intro k; simpa only [← mul_assoc, ← mul_div_assoc] using entry k]
  rw [← mul_sum, fixed.row]
  ring

-- Any left kernel vector of a row Gram matrix also kills every column.
private theorem kill_column {ι κ : Type*} [Fintype ι] (I : Finset κ)
    (L : ι → κ → ℤ) (w : ι → ℤ)
    (null : ∀ j, ∑ i, w i * ∑ x ∈ I, L i x * L j x = 0)
    (x : κ) (hx : x ∈ I) : ∑ i, w i * L i x = 0 := by
  let v (y) := ∑ i, w i * L i y
  have orth (j) : ∑ y ∈ I, v y * L j y = 0 := by
    simp only [v, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, null]
  have norm : ∑ y ∈ I, v y * v y = 0 := by
    calc
      _ = ∑ j, w j * ∑ y ∈ I, v y * L j y := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [show v y * v y = v y * ∑ i, w i * L i y from rfl, mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = 0 := by simp [orth]
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_self_nonneg _)).mp norm x hx)

/-- Dominance and the residual Gram identity imply that every nonunit
simple occurs in restriction row 9 or 15. -/
theorem six_support {D : Type*} [Category* D] [FusionCategory ℂ D] (X : Fin 29 → D)
    (gram : ∀ i j, (nonunitHomRank (X i) (X j) : ℝ) = residualGram (candidate 0 3) i j)
    (dom : ∀ i : SimpleClass D, i ≠ fusionUnitClass ℂ → ∃ j, 0 < Module.finrank ℂ (i.rep ⟶ X j))
    (i : SimpleClass D) (hi : i ≠ fusionUnitClass ℂ) :
    0 < Module.finrank ℂ (i.rep ⟶ X 9) + Module.finrank ℂ (i.rep ⟶ X 15) := by
  let := SimpleClass.fintype ℂ D
  let I := univ.erase (fusionUnitClass (C := D) ℂ)
  let L (j : Fin 29) (x : SimpleClass D) : ℤ := Module.finrank ℂ (x.rep ⟶ X j)
  have null (j) : ∑ k, weight k * ∑ x ∈ I, L k x * L j x = 0 := by
    have eq := gram_relation j
    simp_rw [← gram, nonunitHomRank_eq] at eq
    unfold L I
    exact_mod_cast eq
  have rel := kill_column I L weight null i (mem_erase.mpr ⟨hi, mem_univ _⟩)
  simp only [weight, sub_mul, add_mul, ite_mul, zero_mul, one_mul,
    sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at rel
  obtain ⟨k,hk⟩ := dom i hi
  have pos : 0 < L k i := by unfold L; exact_mod_cast hk
  have nn (j) : 0 ≤ L j i := Nat.cast_nonneg _
  have total := single_le_sum (f := fun j => L j i) (fun j _ => nn j) (mem_univ k)
  have target : 0 < L 9 i + L 15 i := by
    have := nn 4
    have := nn 9
    have := nn 15
    omega
  unfold L at target
  exact_mod_cast target

end CatLib.MoritaClassification

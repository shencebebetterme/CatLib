/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:29:50 +08:00
-/
module

public import CatLib.NumberTheory.UnitEquation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Order.Minimal

/-! # Extracting a proper ratio equation from a linear dependence

Fix any nonzero term `bᵢxᵢ` of a relation `∑ⱼ bⱼxⱼ = 0`. Choose a minimal
subsum of the other terms equal to `−bᵢxᵢ`. Dividing by this value gives
a proper equation on fewer variables, with unknowns `xⱼ/xᵢ` still in the
same multiplicative subgroup. The choice of distinguished index is free.

See Evertse, *On sums of S-units and linear recurrences*.
-/

@[expose] public section
namespace CatLib.UnitEquation

variable {I : Type*}

/-- Any nonzero finite sum has a nonempty subfamily of the same sum
with no nonempty zero subsum. This uses only a commutative additive monoid. -/
theorem exists_proper_subsum {A : Type*} [AddCommMonoid A] (s : Finset I) (f : I → A)
    (h : (∑ i ∈ s, f i) ≠ 0) :
    ∃ t : Finset I, t ⊆ s ∧ t.Nonempty ∧ (∑ i ∈ t, f i) = ∑ i ∈ s, f i ∧
      ∀ u : Finset I, u ⊆ t → u.Nonempty → (∑ i ∈ u, f i) ≠ 0 := by
  classical
  obtain ⟨t, ht, he, hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun t : Finset I => (∑ i ∈ t, f i) = ∑ i ∈ s, f i) s rfl
  refine ⟨t, ht, Finset.nonempty_of_ne_empty ?_, he, ?_⟩
  · rintro rfl
    exact h (he.symm.trans (Finset.sum_empty))
  · intro u hu hne hz
    have hs : (∑ i ∈ t \ u, f i) = ∑ i ∈ s, f i := by
      rw [← he, ← Finset.sum_sdiff hu, hz, add_zero]
    obtain ⟨j, hj⟩ := hne
    exact (Finset.mem_sdiff.mp (hm hs Finset.sdiff_subset (hu hj))).2 hj

variable {K : Type*} [Field K] {G : Subgroup Kˣ}

/-- Ratios in `G` evaluate to ratios of the underlying field elements. -/
@[simp] theorem value_div (x : I → G) (i j : I) :
    value (fun l => x l / x i) j = value x j / value x i := by
  exact Units.val_div_eq_div_val (x j).val (x i).val

/-- Normalizing by `−bᵢxᵢ` scales every subsum by the same factor. -/
theorem ratio_sum (t : Finset I) (b : I → K) (x : I → G) (i : I) :
    (∑ j ∈ t, (-b j / b i) * value (fun l => x l / x i) j) =
      -(∑ j ∈ t, b j * value x j) / (b i * value x i) := by
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [value_div, div_mul_div_comm, neg_mul]

/-- Every nonzero term of a linear dependence can serve as denominator
for a proper equation `∑ⱼ (−bⱼ/bᵢ)(xⱼ/xᵢ) = 1` on a smaller support. -/
theorem exists_ratio_equation_at (s : Finset I) (b : I → K) (x : I → G) {i : I}
    (hi : i ∈ s) (hb : b i ≠ 0) (hz : ∑ j ∈ s, b j * value x j = 0) :
    ∃ t : Finset I, t ⊆ s ∧ i ∉ t ∧ t.Nonempty ∧
      Proper t (fun j => -b j / b i) (fun j => x j / x i) := by
  classical
  have hn := mul_ne_zero hb (value_ne_zero x i)
  have he : (∑ j ∈ s.erase i, b j * value x j) = -(b i * value x i) :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add s _ hi).trans hz)
  obtain ⟨t, ht, hne, hs, hproper⟩ := exists_proper_subsum (s.erase i)
    (fun j => b j * value x j) (by rw [he]; exact neg_ne_zero.mpr hn)
  refine ⟨t, ht.trans (Finset.erase_subset _ _), fun h => Finset.notMem_erase i s (ht h), hne, ?_, ?_⟩
  · rw [ratio_sum, hs, he, neg_neg, div_self hn]
  · intro u hu hnu
    rw [ratio_sum]
    exact div_ne_zero (neg_ne_zero.mpr (hproper u hu hnu)) hn

/-- A nontrivial homogeneous relation yields a proper ratio equation on
a nonempty strict subset without enlarging the group of units. -/
theorem exists_ratio_equation (s : Finset I) (b : I → K) (x : I → G)
    (hb : ∃ i ∈ s, b i ≠ 0) (hz : ∑ i ∈ s, b i * value x i = 0) :
    ∃ i ∈ s, ∃ t : Finset I, t ⊆ s ∧ i ∉ t ∧ t.Nonempty ∧
      Proper t (fun j => -b j / b i) (fun j => x j / x i) := by
  obtain ⟨i, hi, hn⟩ := hb
  exact ⟨i, hi, exists_ratio_equation_at s b x hi hn hz⟩

end CatLib.UnitEquation

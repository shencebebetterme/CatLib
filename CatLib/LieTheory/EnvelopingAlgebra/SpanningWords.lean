/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:08:40 +08:00
-/
module

public import CatLib.HopfAlgebra.EnvelopingPBW
public import CatLib.LieTheory.EnvelopingAlgebra.Filtration
public import Mathlib.Data.List.Sort

/-! # The filtered spanning part of the Poincaré–Birkhoff–Witt theorem

An adjacent transposition changes a word by a bracket times a shorter word.
Consequently sorting preserves each product modulo the preceding filtration piece.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory
open UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra.Ordered
open scoped Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L I : Type*} [Field K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "F" => envelopingFiltration K L

private theorem filtration_mono : Monotone F := fun _ _ h =>
  pow_le_pow_right' (show (1 : Submodule K U) ≤ 1 ⊔ (ι K (L := L)).toLinearMap.range
    from le_sup_left) h

private theorem generator_mem (x : L) : ι K x ∈ F 1 := by
  rw [envelopingFiltration, pow_one]
  exact le_sup_right (b := (ι K (L := L)).toLinearMap.range) ⟨x, rfl⟩

private abbrev value (b : Module.Basis I K L) (xs : List I) : U :=
  (xs.map (fun i => ι K (b i))).prod

private theorem value_mem (b : Module.Basis I K L) (xs : List I) : value b xs ∈ F xs.length := by
  induction xs with
  | nil => simpa only [value, List.map_nil, List.prod_nil, List.length_nil,
      envelopingFiltration, pow_zero] using (Submodule.one_le.mp (le_refl (1 : Submodule K U)))
  | cons i xs ih =>
    simpa only [value, List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm 1]
      using mul_mem_envelopingFiltration K L (generator_mem (b i)) ih

/-- Modulo the preceding filtered piece, a product depends only on the multiset of letters. -/
theorem envelopingWord_sub_mem_of_perm (b : Module.Basis I K L) {xs ys : List I}
    (h : xs.Perm ys) {p : ℕ} (len : xs.length ≤ p + 1) :
    (xs.map (fun i => ι K (b i))).prod - (ys.map (fun i => ι K (b i))).prod ∈ F p := by
  change value b xs - value b ys ∈ _
  induction h generalizing p with
  | nil => simp
  | @cons i xs ys h ih =>
    cases p with
    | zero =>
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by simpa using len)
      obtain rfl : ys = [] := h.symm.eq_nil
      simp
    | succ p =>
      change ι K (b i) * value b xs - ι K (b i) * value b ys ∈ F (p + 1)
      rw [← mul_sub]
      simpa only [Nat.add_comm 1] using
        mul_mem_envelopingFiltration K L (generator_mem (b i)) (ih (by simpa using len))
  | swap i j xs =>
    have bracket := (ι K (L := L)).map_lie (b j) (b i)
    change ι K ⁅b j, b i⁆ = ι K (b j) * ι K (b i) - ι K (b i) * ι K (b j) at bracket
    change ι K (b j) * (ι K (b i) * value b xs) - ι K (b i) * (ι K (b j) * value b xs) ∈ _
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← bracket]
    exact filtration_mono (by simp only [List.length_cons] at len; omega)
      (mul_mem_envelopingFiltration K L (generator_mem ⁅b j, b i⁆) (value_mem b xs))
  | @trans xs ys zs h₁ h₂ ih₁ ih₂ =>
    have add := (F p).add_mem (ih₁ len) (ih₂ (h₁.length_eq ▸ len))
    simpa using add

variable [LinearOrder I] (b : Module.Basis I K L)

private abbrev boundedWords (p : ℕ) : Set U :=
  Set.range (fun w : {w : Word I // w.val.length ≤ p} => value b w.val.val)

/-- Ordered basis words of length at most `p` span the `p`th enveloping filtration
piece (Kirillov, Theorem 5.11). Spanning only needs a linear order. -/
theorem orderedWords_span (p : ℕ) :
    Submodule.span K (Set.range (fun w : {w : Word I // w.val.length ≤ p} =>
      (w.val.val.map (fun i => ι K (b i))).prod)) = envelopingFiltration K L p := by
  change Submodule.span K (boundedWords b p) = F p
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    exact filtration_mono hw (value_mem b w.val)
  induction p with
  | zero =>
    rw [envelopingFiltration, pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨⟨⟨[], by simp⟩, by simp⟩, rfl⟩
  | succ p ih =>
    let W := Submodule.span K (boundedWords b (p + 1))
    have lower : F p ≤ W := ih.trans (Submodule.span_mono (by
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      exact ⟨⟨w, Nat.le_succ_of_le hw⟩, rfl⟩))
    have sorted (xs : List I) (len : xs.length ≤ p + 1) : value b xs ∈ W := by
      let w : Word I := ⟨xs.mergeSort _, List.pairwise_mergeSort' (· ≤ ·) xs⟩
      have perm : xs.Perm w.val := (List.mergeSort_perm xs _).symm
      have diff := lower (envelopingWord_sub_mem_of_perm b perm len)
      change value b xs - value b w.val ∈ W at diff
      have term : value b w.val ∈ W := Submodule.subset_span ⟨⟨w, perm.length_eq ▸ len⟩, rfl⟩
      simpa only [sub_add_cancel] using W.add_mem diff term
    have ranges : (ι K (L := L)).toLinearMap.range =
        Submodule.span K (Set.range fun i => ι K (b i)) := by
      rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
      rfl
    change (1 ⊔ (ι K (L := L)).toLinearMap.range) ^ (p + 1) ≤ W
    rw [pow_succ', Submodule.sup_mul, one_mul, sup_le_iff]
    refine ⟨lower, (mul_le_mul_right ih _).trans ?_⟩
    rw [ranges, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
    exact sorted (i :: w.val) (by simpa using hw)

end CatLib.LieTheory

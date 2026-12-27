/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:54:31 +08:00
-/
module

public import CatLib.ModularFunctor.GradedSurgery
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Translation of a single colour in a framed linking matrix

The two halves of a symmetric row occur in different places in the
upper-triangular product for the weight. Translating one label multiplies
the weight by exactly one character factor for the full row.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open Finset
open scoped Classical

variable {ι G L k : Type*} [Fintype ι] [LinearOrder ι] [CommGroup G] [Field k]
  {A : Matrix ι ι ℤ} {t : L → k} {S : L → L → k} {d : L → G} {c : G}

/-- The contribution from component `i` and all its crossings with later components. -/
def rowWeight (t : L → k) (S : L → L → k) (A : Matrix ι ι ℤ) (x : ι → L) (i : ι) : k :=
  t (x i) ^ A i i * ∏ j ∈ univ.filter (i < ·), S (x i) (x j) ^ A i j

/-- Weight of the specified simple labelling in a pointed surgery sum. -/
def colourWeight (t : L → k) (S : L → L → k) (A : Matrix ι ι ℤ) (x : ι → L) : k :=
  ∏ i, rowWeight t S A x i

/-- Apply a permutation of labels on just one component. -/
def translateAt (p : ι) (P : Equiv.Perm L) : Equiv.Perm (ι → L) :=
  Equiv.piCongrRight fun i => if i = p then P else Equiv.refl L

omit [Fintype ι] in
theorem translateAt_apply (p : ι) (P : Equiv.Perm L) (x : ι → L) (i : ι) :
    translateAt p P x i = if i = p then P (x i) else x i := by
  by_cases hi : i = p <;> simp [translateAt, hi]

private theorem translated_row (hA : A.IsSymm) (p : ι) (P : Equiv.Perm L)
    (a : k) (b : L → k)
    (ht : ∀ l, t (P l) = a * b l * t l)
    (hS : ∀ l j, S (P l) j = b j * S l j)
    (hS' : ∀ l j, S l (P j) = b l * S l j)
    (x : ι → L) (i : ι) :
    rowWeight t S A (translateAt p P x) i =
      ((if i = p then a ^ A p p * ∏ j ∈ univ.filter (p ≤ ·), b (x j) ^ A p j else 1) *
        (if i < p then b (x i) ^ A p i else 1)) * rowWeight t S A x i := by
  by_cases hi : i = p
  · subst i
    have upper : univ.filter (p ≤ ·) = insert p (univ.filter (p < ·)) := by
      ext j
      simp [le_iff_eq_or_lt, eq_comm]
    have off :
        (∏ j ∈ univ.filter (p < ·), S (translateAt p P x p) (translateAt p P x j) ^ A p j) =
        ∏ j ∈ univ.filter (p < ·), b (x j) ^ A p j * S (x p) (x j) ^ A p j := by
      apply prod_congr rfl
      intro j hj
      have hne := ((mem_filter.mp hj).2).ne'
      simp [translateAt_apply, hne, hS, mul_zpow]
    rw [rowWeight, off, rowWeight, prod_mul_distrib, upper, prod_insert (by simp)]
    simp only [translateAt_apply, ite_true, lt_self_iff_false, ite_false, ht, mul_zpow]
    ring
  · have off :
        (∏ j ∈ univ.filter (i < ·), S (translateAt p P x i) (translateAt p P x j) ^ A i j) =
        ∏ j ∈ univ.filter (i < ·),
          (if j = p then b (x i) ^ A p i else 1) * S (x i) (x j) ^ A i j := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = p
      · subst j
        simp [translateAt_apply, hi, hS', mul_zpow, hA.apply i p]
      · simp [translateAt_apply, hi, hj]
    rw [rowWeight, off, rowWeight, prod_mul_distrib, prod_ite_eq']
    simp only [translateAt_apply, hi, ite_false, mem_filter, mem_univ, true_and]
    ring

/-- The diagonal twist contributes once and every linking number contributes once. -/
theorem translated_colourWeight (hA : A.IsSymm) (p : ι) (P : Equiv.Perm L)
    (a : k) (b : L → k)
    (ht : ∀ l, t (P l) = a * b l * t l)
    (hS : ∀ l j, S (P l) j = b j * S l j)
    (hS' : ∀ l j, S l (P j) = b l * S l j) (x : ι → L) :
    colourWeight t S A (translateAt p P x) =
      (a ^ A p p * ∏ j, b (x j) ^ A p j) * colourWeight t S A x := by
  simp only [colourWeight, translated_row hA p P a b ht hS hS', prod_mul_distrib,
    prod_ite_eq', mem_univ, ite_true]
  rw [← prod_filter, mul_assoc (a ^ A p p), mul_comm (∏ j ∈ univ.filter (p ≤ ·), _)]
  have h := prod_filter_mul_prod_filter_not univ (· < p) (fun j => b (x j) ^ A p j)
  simp only [not_lt] at h
  rw [h]

/-- The transformation of twists and pairings supplies character symmetry. -/
theorem hasCharacterSymmetry_of_labels (hA : A.IsSymm) (hc : c * c = 1)
    (hsym : ∀ l j, S l j = S j l)
    (P : (G →* kˣ) → Equiv.Perm L)
    (hd : ∀ χ l, d (P χ l) = d l)
    (ht : ∀ χ l, t (P χ l) = (χ c : k) * (χ (d l) : k) * t l)
    (hS : ∀ χ l j, S (P χ l) j = (χ (d j) : k) * S l j) :
    HasCharacterSymmetry A c (fun x => d ∘ x) (colourWeight t S A) := by
  intro i χ
  refine ⟨translateAt i (P χ), ?_, fun x => ?_⟩
  · intro x
    funext j
    by_cases hj : j = i <;> simp [translateAt_apply, hj, hd]
  · have hS' (l j) : S l (P χ j) = (χ (d l) : k) * S l j := by
      rw [hsym, hS, hsym]
    rw [translated_colourWeight hA i (P χ) (χ c : k) (fun j => (χ (d j) : k)) (ht χ) (hS χ) hS']
    rw [div_eq_mul_inv, ← inv_zpow, inv_eq_of_mul_eq_one_right hc, mul_comm _ (c ^ _)]
    simp only [Function.comp_apply, map_mul, map_zpow, map_prod, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Units.coe_prod]

end CatLib.ModularFunctor.GradedSurgery

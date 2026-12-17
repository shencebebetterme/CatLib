/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:08:43 +08:00
-/
module

public import CatLib.LieTheory.BracketSeries
public import Mathlib.Algebra.Lie.Classical

/-! # The Lie algebras of triangular matrices -/

@[expose] public section
namespace CatLib.LieTheory
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A matrix whose only possible nonzero entries lie at least `k` diagonals
above the main diagonal. For `k = 0` this means upper triangular. -/
def SupportedAbove (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j.val < i.val + k → A i j = 0

theorem SupportedAbove.mono {k l : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (h : SupportedAbove k A) (hl : l ≤ k) : SupportedAbove l A :=
  fun i j hij => h i j (by omega)

/-- Multiplying adds the minimum superdiagonal distances. -/
theorem SupportedAbove.mul {k l : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : SupportedAbove k A) (hB : SupportedAbove l B) : SupportedAbove (k + l) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : r.val < i.val + k
  · rw [hA i r hr, zero_mul]
  · rw [hB r j (by omega), mul_zero]

theorem SupportedAbove.lie {k l : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : SupportedAbove k A) (hB : SupportedAbove l B) : SupportedAbove (k + l) ⁅A, B⁆ := by
  intro i j hij
  change (A * B) i j - (B * A) i j = 0
  rw [hA.mul hB i j hij, hB.mul hA i j (by omega), sub_zero]

theorem SupportedAbove.eq_zero {k : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : SupportedAbove k A) (hn : n ≤ k) : A = 0 := by
  ext i j
  exact hA i j (by have := j.isLt; omega)

private theorem upper_mul_diag {A B : Matrix (Fin n) (Fin n) R}
    (hA : SupportedAbove 0 A) (hB : SupportedAbove 0 B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro r _ hri
    rcases lt_or_gt_of_ne hri with h | h
    · rw [hA i r (by simpa using h), zero_mul]
    · rw [hB r i (by simpa using h), mul_zero]
  · simp

/-- A bracket of two upper triangular matrices is strictly upper triangular. -/
theorem SupportedAbove.upper_lie {A B : Matrix (Fin n) (Fin n) R}
    (hA : SupportedAbove 0 A) (hB : SupportedAbove 0 B) : SupportedAbove 1 ⁅A, B⁆ := by
  intro i j hij
  by_cases h : i = j
  · subst j
    change (A * B) i i - (B * A) i i = 0
    rw [upper_mul_diag hA hB, upper_mul_diag hB hA, mul_comm, sub_self]
  · exact hA.lie hB i j (by have : i.val ≠ j.val := fun hv => h (Fin.ext hv); omega)

/-- The `k`th superdiagonal filtration subalgebra. Terms zero and one are the
upper triangular and strictly upper triangular Lie algebras. -/
def triangularMatrixLie (R : Type*) [CommRing R] (n k : ℕ) : LieSubalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | SupportedAbove k A}
  zero_mem' := by intro i j _; rfl
  add_mem' := by
    intro A B hA hB i j hij
    change A i j + B i j = 0
    rw [hA i j hij, hB i j hij, add_zero]
  smul_mem' := by
    intro r A hA i j hij
    change r * A i j = 0
    rw [hA i j hij, mul_zero]
  lie_mem' := by
    intro A B hA hB
    exact (SupportedAbove.lie hA hB).mono (by omega)

/-- The Lie algebra of upper triangular matrices is solvable, over any commutative ring. -/
theorem upperTriangular_isSolvable (R : Type*) [CommRing R] (n : ℕ) :
    LieAlgebra.IsSolvable (triangularMatrixLie R n 0) := by
  apply (solvable_iff_balancedLieBrackets (R := R)).mpr
  have depth (k : ℕ) : ∀ A ∈ balancedLieBrackets (triangularMatrixLie R n 0) k,
      SupportedAbove k A.val := by
    induction k with
    | zero => exact fun A _ => A.property
    | succ k ih =>
      rintro _ ⟨A, hA, B, hB, rfl⟩
      cases k with
      | zero => exact (ih A hA).upper_lie (ih B hB)
      | succ k => exact ((ih A hA).lie (ih B hB)).mono (by omega)
  exact ⟨n, fun A hA => Subtype.ext ((depth n A hA).eq_zero le_rfl)⟩

/-- The Lie algebra of strictly upper triangular matrices is nilpotent.
Each entry in a nested bracket increases its minimum superdiagonal distance. -/
theorem strictlyUpperTriangular_isNilpotent (R : Type*) [CommRing R] (n : ℕ) :
    LieRing.IsNilpotent (triangularMatrixLie R n 1) := by
  apply (nilpotent_iff_nested (R := R)).mpr
  have depth (xs : List (triangularMatrixLie R n 1)) (A : triangularMatrixLie R n 1) (k : ℕ)
      (hA : SupportedAbove k A.val) :
      SupportedAbove (k + xs.length) ((xs.foldl (fun m x => ⁅x, m⁆) A).val) := by
    induction xs generalizing A k with
    | nil => simpa using hA
    | cons x xs ih =>
      have h := ih (⁅x, A⁆) (1 + k) (SupportedAbove.lie x.property hA)
      simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  exact ⟨n, fun A xs hx => Subtype.ext ((depth xs A 1 A.property).eq_zero (by omega))⟩

end CatLib.LieTheory

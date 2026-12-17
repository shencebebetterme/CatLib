/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:14:22 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.ReconstructionExternal

/-! # The returning paths

The trace determines the last diagonal of the vector projection.
Symmetry and the two rank-one relations fix the mixed products up to sign.
Orthogonality then fixes all signs, without choosing bases for the paths.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1000000

variable {p : Target → Path → ℂ} {w r : Path → ℂ} {H : Target → Matrix Path Path ℂ}
    (A : Annulus) (T : Arithmetic p w r H)

namespace Arithmetic
include T

theorem vacuum_ne (i : Path) : w i ≠ 0 := by
  intro h
  apply D_ne (pathTarget i)
  rw [← T.vacuum i,h,mul_zero,zero_mul]

/-- A row of products with the prescribed squares and zero sum is fixed
by its value on the diagonal. -/
theorem row_sign (i : Path) (v : Path → ℂ) (s : ℂ)
    (diag : v i = s * r i * w i) (zero : ∑ j, v j = 0)
    (sq : ∀ j, v j ^ 2 = (s * r j * w j)^2) :
    ∀ j, v j = s * r j * w j := by
  classical
  by_cases hs : s = 0
  · intro j
    have h := sq j
    simp [hs] at h ⊢
    exact h
  let ε := fun j => decide (v j = s * r j * w j)
  have e (j : Path) : v j = s * ((if ε j then 1 else -1 : ℂ) * r j * w j) := by
    by_cases h : v j = s * r j * w j
    · simp [ε,h,mul_assoc]
    · have a := (sq_eq_sq_iff_eq_or_eq_neg.mp (sq j)).resolve_left h
      simp only [ε,decide_eq_true_eq,h,ite_false]
      linear_combination a
  have sum := zero
  simp_rw [e,← Finset.mul_sum] at sum
  have signs := T.signs ε ((mul_eq_zero.mp sum).resolve_left hs)
  intro j
  exact of_decide_eq_true ((signs j i).trans (by simp [ε,diag]))

end Arithmetic

namespace Annulus
include T

theorem vacuum_weight (i : Path) : A.P0 6 i i = w i :=
  mul_left_cancel₀ (D_ne 6) (mul_right_cancel₀ (D_ne 1)
    ((A.trace0 i).trans (T.vacuum i).symm))

theorem vector_weight (i : Path) : A.P1 6 i i = p 6 i := by
  have away (a : Target) (ne : a ≠ 6) : A.P1 a i i = p a i := by
    have cases := (show ∀ l, l ≠ 6 → l = 0 ∨ external l ∨ paired l by decide +kernel) a ne
    rcases cases with rfl|ha|ha
    · have n := (show ∀ i, ¬ active 0 i by decide +kernel) i
      rw [A.supp1 0 i i (.inl n),T.pad 0 i n]
    · exact A.external_projection T ha i
    · rw [A.zero1 a ha.absent,T.absent a i ha]; rfl
  have eq := (A.trace1 i).trans (T.trace i).symm
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_eq_single 6] at eq
  · exact mul_left_cancel₀ (D_ne 6) (sub_eq_zero.mp eq)
  · intro a _ ne
    rw [away a ne,sub_self]
  · simp

/-- The basis-independent mixed products of the two projectors. -/
theorem mixed (i j : Path) :
    A.P1 6 i j * A.P0 6 j i = r i * p 6 j / r j * w i := by
  let v k := A.P1 6 i k * A.P0 6 k i
  have diag : v i = p 6 i / r i * r i * w i := by
    unfold v
    rw [A.vacuum_weight T,A.vector_weight T,div_mul_cancel₀ _ (T.rne i)]
  have zero : ∑ k, v k = 0 := by
    change (A.P1 6 * A.P0 6) i i = 0
    rw [A.orth]; rfl
  have sq (k : Path) : v k ^ 2 = (p 6 i / r i * r k * w k)^2 := by
    calc
      _ = (A.P1 6 i k * A.P1 6 k i) * (A.P0 6 i k * A.P0 6 k i) := by
        unfold v
        rw [pow_two]
        linear_combination (A.P1 6 i k * A.P0 6 k i) * A.symm i k
      _ = (p 6 i * p 6 k) * (w i * w k) := by
        rw [A.rank1 6 i k k i,A.rank0 6 i k k i,A.vector_weight T,A.vector_weight T,
          A.vacuum_weight T,A.vacuum_weight T]
      _ = _ := by
        have nz := T.rne i
        field_simp
        linear_combination -(p 6 i * w k) * T.square i k
  refine (T.row_sign i v _ diag zero sq j).trans ?_
  have ni := T.rne i
  have nj := T.rne j
  field_simp
  linear_combination T.square i j

theorem relative_entry (i j : Path) :
    A.C 6 i j * w j = H 6 i j * A.P0 6 i j := by
  have ne : ¬ paired 6 := by decide
  have h := T.denom 6 i j (returning_active i) (returning_active j) (.inl ne)
  have t : A.P1 6 i j * w j = r i * p 6 j / r j * A.P0 6 i j := by
    apply mul_left_cancel₀ (T.vacuum_ne i)
    have b := A.rank0 6 i j j i
    rw [A.vacuum_weight T,A.vacuum_weight T] at b
    linear_combination A.P0 6 i j * A.mixed T i j - A.P1 6 i j * b
  rw [A.entry (returning_active i) h,T.returning,add_mul,add_mul]
  congr 1
  · by_cases e : i = j
    · subst j
      rw [A.vacuum_weight T]
    · simp [e]
  · linear_combination (f 6 i j * skein e1) * t

theorem returning_product (i j k : Path) :
    A.C 6 i k * A.Ci 6 k j * w j =
      H 6 i k * (ratio 6 k j * H 6 k j) * A.P0 6 i j := by
  have b := A.rank0 6 i k k j
  rw [A.vacuum_weight T] at b
  apply mul_left_cancel₀ (T.vacuum_ne k)
  rw [A.inv]
  change w k * (A.C 6 i k * (ratio 6 k j * A.C 6 k j) * w j) = _
  linear_combination
    (w k * A.C 6 i k * ratio 6 k j) * A.relative_entry T k j +
    (ratio 6 k j * H 6 k j * A.P0 6 k j) * A.relative_entry T i k +
    (ratio 6 k j * H 6 k j * H 6 i k) * b

end Annulus
end CatLib.WZW.ExceptionalFour

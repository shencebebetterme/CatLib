/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:50:25 +08:00
-/
module

public import CatLib.FusionRing.BasedRingPowers
public import CatLib.FusionRing.Grading.UniversalGrading
public import CatLib.FusionRing.Dimension.RegularCharacter

/-! # Support of powers and equality in the dimension bound

A normalized linear functional bounded on the basis by the dimension
character can achieve that bound on a positive sum only if it achieves
it with the same phase on each summand.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace CatLib
variable {I A : Type*} [Fintype I] [Ring A]

namespace PositiveBasis
variable (B : PositiveBasis I A)

/-- Every basis element occurs in a nonnegative power of x. -/
def PowerGenerates (x : A) : Prop := ∀ i, ∃ n : ℕ, B.basis.repr (x ^ n) i ≠ 0

theorem pow_coords_nonneg {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i) (n : ℕ) :
    ∀ i, 0 ≤ B.basis.repr (x ^ n) i := by
  induction n with
  | zero => rw [pow_zero]; exact B.one_nonneg
  | succ n ih => rw [pow_succ]; exact B.mul_coords_nonneg ih hx

/-- Positive coefficients cannot cancel in a product. -/
theorem mul_coord_ne_zero {x y : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
    (hy : ∀ i, 0 ≤ B.basis.repr y i) {i j l : I} (hi : B.basis.repr x i ≠ 0)
    (hj : B.basis.repr y j ≠ 0) (h : B.coeff i j l ≠ 0) :
    B.basis.repr (x * y) l ≠ 0 := by
  apply ne_of_gt
  change 0 < B.basis.coord l (x * y)
  rw [← B.basis.sum_repr x, ← B.basis.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul]
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ =>
    _root_.mul_nonneg (hy a) (_root_.mul_nonneg (hx b) (B.mul_nonneg b a l))) ?_
  refine ⟨j, Finset.mem_univ _, Finset.sum_pos' (fun b _ =>
    _root_.mul_nonneg (hy j) (_root_.mul_nonneg (hx b) (B.mul_nonneg b j l))) ?_⟩
  exact ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hy j) hj.symm)
    (mul_pos (lt_of_le_of_ne (hx i) hi.symm) (lt_of_le_of_ne (B.mul_nonneg i j l) h.symm))⟩

theorem occurs_pow_add {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
    {i j l : I} {m n : ℕ} (hi : B.basis.repr (x ^ m) i ≠ 0)
    (hj : B.basis.repr (x ^ n) j ≠ 0) (h : B.coeff i j l ≠ 0) :
    B.basis.repr (x ^ (m+n)) l ≠ 0 := by
  rw [pow_add]
  exact B.mul_coord_ne_zero (B.pow_coords_nonneg hx m) (B.pow_coords_nonneg hx n) hi hj h

/-- Equality at a positive element forces equality at every constituent. -/
theorem eq_of_dimension_bound (d : A →+* ℝ) (v : A →ₗ[ℤ] ℂ)
    {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i) {t : ℂ} (ht : t ≠ 0)
    (bound : ∀ i, ‖v (B.basis i)‖ ≤ ‖t‖ * d (B.basis i))
    (eq : v x = t * d x) {i : I} (hi : B.basis.repr x i ≠ 0) :
    v (B.basis i) = t * d (B.basis i) := by
  have norm (j) : ‖v (B.basis j) / t‖ ≤ d (B.basis j) := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr ht), mul_comm]
    exact bound j
  let L := Complex.reCLM.toLinearMap.restrictScalars ℤ
  let p : A →ₗ[ℤ] ℝ := d.toIntLinearMap - L.comp (t⁻¹ • v)
  have val (y : A) : p y = d y - (v y / t).re := by
    rw [div_eq_inv_mul]
    rfl
  have pos (j) : 0 ≤ p (B.basis j) := by
    rw [val, sub_nonneg]
    exact (Complex.re_le_norm _).trans (norm j)
  have zero : p x = 0 := by
    rw [val, eq, mul_div_cancel_left₀ _ ht, Complex.ofReal_re, sub_self]
  rw [← B.basis.sum_repr x, map_sum] at zero
  simp only [map_smul] at zero
  simp only [zsmul_eq_mul] at zero
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    _root_.mul_nonneg (show (0 : ℝ) ≤ (B.basis.repr x j : ℝ) by exact_mod_cast hx j) (pos j))).mp zero i (Finset.mem_univ _)
  have re := (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hi)
  rw [val, sub_eq_zero] at re
  have nz := norm i
  rw [re] at nz
  have im := Complex.abs_re_eq_norm.mp (le_antisymm (Complex.abs_re_le_norm _)
    (nz.trans (le_abs_self _)))
  rw [mul_comm, ← div_eq_iff ht]
  exact Complex.ext re.symm im

end PositiveBasis
end CatLib

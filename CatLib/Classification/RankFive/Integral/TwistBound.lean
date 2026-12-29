/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:10:01 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonGenerators

/-! # A two-entry obstruction in a row of the modular matrix

On a row with zero diagonal the first inverse-twist moment vanishes.
Two real entries in twist-one columns can therefore carry at most half
the squared norm. This is the estimate behind the dimension-48 case in
*Grothendieck rings of rank 5*, §8.2.
-/

@[expose] public section
namespace CatLib.RankFive.Integral
open Matrix Finset
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

private theorem pair_le {I : Type*} [Fintype I] (f : I → ℝ)
    (pos : ∀ j, 0 ≤ f j) {u v : I} (ne : u ≠ v) : f u + f v ≤ ∑ j, f j := by
  classical
  rw [← sum_erase_add _ _ (mem_univ v)]
  exact add_le_add_left (single_le_sum (fun i _ => pos i)
    (mem_erase.mpr ⟨ne,mem_univ _⟩)) _

theorem square_mass {I : Type*} [Fintype I] [DecidableEq I] (S : Matrix I I ℂ)
    (symm : ∀ i j, S i j = S j i) (unitary : Sᴴ * S = 1) (i : I) :
    ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix I I ℂ => M i i) unitary
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_one]
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [symm i j, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,Complex.ofReal_pow]

/-- An integral entry vanishes if a different entry on its unit row is nonzero. -/
theorem integral_entry_eq_zero {I : Type*} [Fintype I] (f : I → ℂ)
    (mass : ∑ j, ‖f j‖ ^ 2 = 1) {i u : I} (iu : i ≠ u)
    (value : ∃ m : ℤ, f i = m) (nz : f u ≠ 0) : f i = 0 := by
  have h := pair_le (fun j => ‖f j‖ ^ 2) (fun _ => sq_nonneg _) iu
  rw [mass] at h
  obtain ⟨m,hm⟩ := value
  rw [hm,Complex.norm_intCast] at h
  have sm : (m : ℝ)^2 < 1 := by
    rw [sq_abs] at h
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)]
  have small : m^2 < 1 := by exact_mod_cast sm
  have m0 : m = 0 := by nlinarith
  rw [hm,m0,Int.cast_zero]

theorem twist_one_pair_bound {I : Type*} [Fintype I] [DecidableEq I] (S : Matrix I I ℂ)
    (t : I → ℂ) (symm : ∀ i j, S i j = S j i) (unitary : Sᴴ * S = 1)
    (norm : ∀ j, ‖t j‖ = 1)
    (modular : S * diagonal (fun j => (t j)⁻¹) * S = diagonal t * S * diagonal t)
    (i u v : I) (ne : u ≠ v) (iu : i ≠ u) (diag : ∃ m : ℤ, S i i = m)
    (nz : S i u ≠ 0) (tu : t u = 1) (tv : t v = 1)
    (ru : conj (S i u) = S i u) (rv : conj (S i v) = S i v) :
    2 * (‖S i u‖ ^ 2 + ‖S i v‖ ^ 2) ≤ 1 := by
  have mass := square_mass S symm unitary i
  have zero : S i i = 0 := integral_entry_eq_zero (S i) mass iu diag nz
  let z (j : I) := S i j * (t j)⁻¹ * S j i
  have moment : ∑ j, z j = 0 := by
    have h := congrArg (fun M : Matrix I I ℂ => M i i) modular
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,zero,mul_zero,zero_mul,
      Matrix.mul_apply] at h
    simpa only [z,Matrix.mul_diagonal] using h
  let f (j : I) := ‖S i j‖ ^ 2 + (z j).re
  have positive (j) : 0 ≤ f j := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (z j))).1
    have val : ‖z j‖ = ‖S i j‖ ^ 2 := by
      unfold z
      rw [norm_mul,norm_mul,norm_inv,norm j,inv_one,mul_one,symm j i,sq]
    rw [val] at h
    unfold f; linarith
  have chosen (j) (tj : t j = 1) (real : conj (S i j) = S i j) :
      f j = 2*‖S i j‖ ^ 2 := by
    unfold f z
    have prod : S i j * S i j = (Complex.normSq (S i j) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self,real]
    rw [tj,inv_one,mul_one,symm j i,prod,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,two_mul]
  have h := pair_le f positive ne
  rw [chosen u tu ru,chosen v tv rv] at h
  have all : ∑ j, f j = 1 := by
    simp only [f,sum_add_distrib,← Complex.re_sum,moment,Complex.zero_re,add_zero,mass]
  rw [all,← mul_add] at h
  exact h

end CatLib.RankFive.Integral

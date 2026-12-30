/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:30:08 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Sign

/-! # Rigidity of the two three-dimensional change-of-basis matrices -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Coefficients
variable {M : Coefficients} {y : ℂ}

namespace Reduced
variable {N : Coefficients} (H : M.Reduced y) (G : N.Reduced y)
include H G

theorem equal_a : M.a = N.a := by
  apply mul_right_cancel₀ H.dim_ne
  linear_combination G.product - H.product

theorem equal_t : M.b00 = N.b00 :=
  mul_right_cancel₀ H.dim_ne (H.oriented.trans G.oriented.symm)

theorem equal_g : M.c00 = N.c00 := by
  have n : M.b00 - 1 ≠ 0 := fun bad => H.top_ne
    (H.leading.symm.trans (by rw [bad,mul_zero]))
  apply mul_right_cancel₀ n
  rw [H.leading,H.equal_t G,G.leading]

omit G in
theorem z_not_sq_one : M.z^2 ≠ 1 := by
  intro bad
  have e : M.a*M.z = -2 := by linear_combination H.crossing - bad
  have eq : M.a^2 = 4 := by
    linear_combination (M.a*M.z-2)*e - M.a^2*bad
  have v : M.a = -3 := by linear_combination H.golden - eq
  rw [v] at eq
  norm_num at eq

variable (phase : M.z = N.z)
include phase

theorem equal_h : M.h = N.h := by
  let r := M.h*M.z
  let s := N.h*M.z
  have t := G.quadratic
  rw [← phase,← H.equal_g G] at t
  have u : (r-s)*(r*s-1) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 H.c00_ne)
    dsimp only [r,s]
    linear_combination (N.h*M.z)*H.quadratic - (M.h*M.z)*t
  rcases mul_eq_zero.mp u with p|p
  · exact mul_right_cancel₀ H.cross_ne (sub_eq_zero.mp p)
  have q : s^3 = M.z := by dsimp only [s]; rw [phase,G.phase_cube]
  have bad : M.z^2 = 1 := by
    calc
      _ = r^3*s^3 := by rw [q,show r^3 = M.z from H.phase_cube,sq]
      _ = (r*s)^3 := (mul_pow r s 3).symm
      _ = _ := by rw [sub_eq_zero.mp p,one_pow]
  exact (H.z_not_sq_one bad).elim

theorem equal_d : M.b20 = N.b20 := by
  apply mul_right_cancel₀ H.h_ne
  rw [H.residual,H.equal_t G,H.equal_h G phase,G.residual]

theorem equal_mixed : M.c02*M.c12 = N.c02*N.c12 := by
  apply mul_left_cancel₀ H.bottom_ne
  have t := H.mixed
  rw [H.first_col,H.b12_eq_c00,H.cross0,H.cross1] at t
  have u := G.mixed
  rw [G.first_col,G.b12_eq_c00,G.cross0,G.cross1,
    ← H.equal_a G,← H.equal_t G,← H.equal_g G,← H.equal_d G phase] at u
  linear_combination t - u

theorem equal_corner : M.c02*M.c20 = N.c02*N.c20 := by
  apply mul_right_cancel₀ H.h_ne
  rw [H.pair_corner,H.equal_h G phase,H.equal_g G,G.pair_corner]

theorem choice : M.c02 = N.c02 ∨ M.c02 = -N.c02 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have ne : M.c20 ≠ 0 := by
    intro bad
    have t := H.pair_corner
    rw [bad,mul_zero,zero_mul] at t
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 H.c00_ne)) H.nontrivial t.symm
  apply mul_right_cancel₀ (mul_ne_zero H.c12_ne ne)
  calc
    _ = (M.c02*M.c12)*(M.c02*M.c20) := by ring
    _ = N.c02^2*(N.c12*N.c20) := by rw [H.equal_mixed G phase,H.equal_corner G phase]; ring
    _ = _ := by rw [H.pair_diag,H.equal_g G,G.pair_diag]

/-- Matching the corner removes the remaining trivalent gauge sign. -/
theorem unique (p : M.c02 = N.c02) : M = N := by
  have v : M.c12 = N.c12 := by
    apply mul_left_cancel₀ H.c02_ne
    rw [H.equal_mixed G phase,p]
  have l : M.c22 = N.c22 := by
    apply mul_right_cancel₀ H.h_ne
    apply mul_left_cancel₀ H.c12_ne
    have t := G.edge
    rw [G.cross1,G.cross11,G.e_eq,← H.equal_g G,← H.equal_h G phase,← v,← p] at t
    have u := H.edge
    rw [H.cross1,H.cross11,H.e_eq] at u
    linear_combination u - t
  apply Coefficients.ext
  · exact H.equal_a G
  · exact phase
  · rw [H.e_eq,G.e_eq]
  · exact H.equal_h G phase
  · exact H.equal_t G
  · rw [H.first,G.first]
  · rw [H.second,G.second]
  · rw [H.first_col,G.first_col,H.equal_t G]
  · rw [H.diagonal,G.diagonal,H.equal_g G]
  · rw [H.b12_eq_c00,G.b12_eq_c00,H.equal_g G]
  · exact H.equal_d G phase
  · apply mul_right_cancel₀ H.h_ne
    rw [H.next_h,H.equal_h G phase,G.next_h,H.equal_t G,H.equal_g G]
  · apply mul_right_cancel₀ H.h_ne
    rw [H.last_h,H.equal_h G phase,G.last_h,H.equal_t G,H.equal_g G]
  · exact H.equal_g G
  · rw [H.cross0,G.cross0,H.equal_g G]
  · exact p
  · rw [H.cross1,G.cross1,H.equal_g G]
  · rw [H.cross11,G.cross11,H.equal_g G,H.equal_h G phase]
  · exact v
  · apply mul_left_cancel₀ H.c02_ne
    rw [H.equal_corner G phase,p]
  · apply mul_left_cancel₀ H.c02_ne
    rw [H.pair_swap,p,G.pair_swap,H.equal_g G]
  · exact l

end Reduced

end Coefficients

end CatLib.RankFour.AdjointE8

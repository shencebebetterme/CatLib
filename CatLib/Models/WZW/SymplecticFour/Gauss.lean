/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:28:37 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Dimensions

/-! # The Gauss sum of `W(sp₆,4)`

We group the thirty-five summands by twist exponent modulo thirty-two
and dimension in the real cyclotomic basis. The odd exponents cancel
in opposite pairs. Dividing the remaining polynomial by `T⁸ + 1`
gives the phase `ζ⁵` times an explicitly positive real number.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private def row (a : Label) : Row := (exponent a % 32, coeff a)

private def rows : List Row :=
  [(0, 1, 0, 0, 0), (0, 1, 0, 0, 0), (16, 3, 2, 1, 0),
   (16, 3, 2, 1, 0), (16, 5, 4, 3, 2), (16, 5, 4, 3, 2),
   (0, 7, 6, 4, 2), (0, 7, 6, 4, 2), (19, 6, 6, 4, 2),
   (3, 6, 6, 4, 2), (4, 2, 2, 2, 2), (20, 6, 6, 4, 2),
   (21, 4, 4, 4, 2), (5, 4, 4, 4, 2), (23, 0, 1, 1, 1),
   (7, 0, 1, 1, 1), (7, 8, 7, 5, 3), (23, 8, 7, 5, 3),
   (8, 2, 2, 1, 0), (8, 2, 2, 1, 0), (24, 4, 4, 3, 2),
   (24, 4, 4, 3, 2), (10, 8, 8, 8, 4), (11, 2, 2, 2, 2),
   (27, 2, 2, 2, 2), (12, 2, 2, 1, 0), (12, 2, 2, 1, 0),
   (28, 4, 4, 3, 2), (28, 4, 4, 3, 2), (29, 4, 4, 4, 2),
   (13, 4, 4, 4, 2), (15, 2, 1, 1, 1), (31, 2, 1, 1, 1),
   (31, 6, 5, 3, 1), (15, 6, 5, 3, 1)]

set_option maxHeartbeats 2000000 in
private theorem table : (Finset.univ : Finset Label).val.map row = (rows : Multiset Row) := by
  decide +kernel

private def term (Q X Y Z : ℂ) (v : Row) : ℂ :=
  (if v.1 < 16 then Q ^ v.1 else -Q ^ (v.1 - 16)) *
    (v.2.1 + v.2.2.1 * X + v.2.2.2.1 * Y + v.2.2.2.2 * Z) ^ 2

private theorem phase (n : ℕ) : (if n % 32 < 16 then q ^ (n % 32)
    else -q ^ (n % 32 - 16)) = q ^ n := by
  have h : q ^ (n % 32) = q ^ n := by
    have a : q ^ 32 = 1 := by rw [show 32 = 16 * 2 from rfl, pow_mul, q_sixteen]; norm_num
    conv_rhs => rw [← Nat.mod_add_div n 32, pow_add, pow_mul, a, one_pow, mul_one]
  split
  · exact h
  · refine Eq.trans ?_ h
    conv_rhs => rw [← Nat.add_sub_of_le (show 16 ≤ n % 32 by omega), pow_add, q_sixteen, neg_one_mul]

private theorem summands :
    ∑ i : Label, i.twist * (dim i : ℂ) ^ 2 = (rows.map (term q x y z)).sum := by
  have eq (i : Label) : i.twist * (dim i : ℂ) ^ 2 = term q x y z (row i) := by
    rw [twist_pow, dim_eq]
    unfold term row
    push_cast
    rw [phase]
  simp_rw [eq]
  change (((Finset.univ : Finset Label).val.map ((term q x y z) ∘ row)).sum) = _
  rw [← Multiset.map_map, table, Multiset.map_coe, Multiset.sum_coe]

private def evenTerms (t X Y Z : ℂ) : ℂ :=
  2 - 2 * (3 + 2 * X + Y) ^ 2 - 2 * (5 + 4 * X + 3 * Y + 2 * Z) ^ 2 +
    2 * (7 + 6 * X + 4 * Y + 2 * Z) ^ 2 +
    t ^ 2 * ((2 + 2 * X + 2 * Y + 2 * Z) ^ 2 - (6 + 6 * X + 4 * Y + 2 * Z) ^ 2) +
    2 * t ^ 4 * ((2 + 2 * X + Y) ^ 2 - (4 + 4 * X + 3 * Y + 2 * Z) ^ 2) +
    t ^ 5 * (8 + 8 * X + 8 * Y + 4 * Z) ^ 2 +
    2 * t ^ 6 * ((2 + 2 * X + Y) ^ 2 - (4 + 4 * X + 3 * Y + 2 * Z) ^ 2)

set_option maxHeartbeats 2500000 in
private theorem cancel_odd (Q X Y Z : ℂ) :
    (rows.map (term Q X Y Z)).sum = evenTerms (Q ^ 2) X Y Z := by
  norm_num [rows, term, evenTerms]
  ring

set_option maxHeartbeats 2500000 in
private theorem reduce (t : ℂ) (ht : t ^ 8 = -1) :
    evenTerms t (t - t ^ 7) (t ^ 2 - t ^ 6) (t ^ 3 - t ^ 5) =
      t ^ 5 * (8 * (2 + (t - t ^ 7)) * (2 + (t ^ 2 - t ^ 6))) := by
  unfold evenTerms
  linear_combination
    (-(24 : ℂ) * t ^ 12 + 24 * t ^ 11 + 48 * t ^ 10 + 64 * t ^ 9 + 8 * t ^ 8 -
      48 * t ^ 7 - 60 * t ^ 6 - 80 * t ^ 5 - 68 * t ^ 4 - 8 * t ^ 3 +
      40 * t ^ 2 + 64 * t + 32) * ht

/-- The positive square root of the global dimension. -/
def globalRoot : ℝ := 8 * (2 + x) * (2 + y)

theorem globalRoot_pos : 0 < globalRoot := by
  have := x_pos
  have := y_pos
  unfold globalRoot
  positivity

/-- The Gauss sum evaluated on the WZW weights. -/
theorem weight_gauss_sum :
    ∑ i : Label, i.twist * (dim i : ℂ) ^ 2 = ζ ^ 5 * (globalRoot : ℂ) := by
  rw [summands, cancel_odd, q_sq, globalRoot]
  push_cast
  rw [x_eq, y_eq, z_eq]
  exact reduce ζ ζ_eight

end CatLib.WZW.SymplecticFour

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:36:28 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahProfile

/-! # Comparing Racah entries by their translated bounds

The translated lists determine the balanced sum up to a reflection
sign. The remaining factor only involves the product of the dimensions
of the intermediate labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah
set_option maxHeartbeats 850000

private theorem distance_reflect (k : ℕ) (l u : List ℤ) (t : ℤ) :
    distanceProduct k (u.map (· - t)) (l.map (· + t)) = distanceProduct k l u := by
  unfold distanceProduct
  have h (x y : ℤ) : x - t + (y + t) = y + x := by omega
  simp only [List.map_map,Function.comp_def,h]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.prod_map_mul]
    rw [ih]

theorem amplitude_reflect (k : ℕ) (l u : List ℤ) (t : ℤ) :
    amplitude k (u.map (· - t)) (l.map (· + t)) = (-1:ℝ)^t * amplitude k l u := by
  have b : balanced k (u.map (· - t)) (l.map (· + t)) =
      (-1:ℝ)^t * balanced k l u := by
    unfold balanced
    rw [← finsum_comp_equiv (Equiv.subLeft t),mul_finsum]
    apply finsum_congr
    intro n
    have i (x : ℤ) : t - n + (x - t) = x - n := by omega
    have j (x : ℤ) : x + t - (t - n) = n + x := by omega
    have sign : (-1:ℝ)^(t-n) = (-1:ℝ)^t * (-1:ℝ)^n := by
      rw [zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0),div_eq_mul_inv,← inv_zpow,inv_neg,inv_one]
    simp only [Equiv.subLeft_apply,sign,List.map_map,Function.comp_def,i,j]
    ac_rfl
  unfold amplitude
  rw [distance_reflect,b]
  ring

/-- Parity of the sign and ordered lower and upper offsets. -/
def profile {k : ℕ} (a b c d x y : Weight k) : ℤ × List ℤ × List ℤ :=
  let A := ((a.val : ℤ)+b.val+x.val)/2
  let B := ((x.val : ℤ)+c.val+d.val)/2
  let C := ((b.val : ℤ)+c.val+y.val)/2
  let D := ((a.val : ℤ)+y.val+d.val)/2
  let E := ((a.val : ℤ)+b.val+c.val+d.val)/2
  let G := ((a.val : ℤ)+x.val+c.val+y.val)/2
  let H := ((b.val : ℤ)+x.val+d.val+y.val)/2
  let t := max (max A B) (max C D)
  ((E+t)%2,ordered [t-A,t-B,t-C,t-D],ordered [k-t,E-t,G-t,H-t])

def value (k : ℕ) (dim : ℝ) (p : ℤ × List ℤ × List ℤ) : ℝ :=
  (-1:ℝ)^p.1 * Real.sqrt dim * amplitude k p.2.1 p.2.2

theorem profile_entry (k : ℕ) (a b c d x y : Weight k)
    (hab : (channels k).allows a b x) (hxc : (channels k).allows x c d)
    (hbc : (channels k).allows b c y) (hay : (channels k).allows a y d) :
    racahF k a b c d x y = (value k (qdim k x * qdim k y) (profile a b c d x y) : ℂ) := by
  rw [normalized_entry k _ _ _ _ _ _ hab hxc hbc hay]
  simp only [value,profile,normalized,neg_one_zpow_eq_ite,Int.even_iff,Int.emod_emod]

end CatLib.SlTwo.Racah

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:22:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RollSplit
import Mathlib.Tactic.Group

/-! # Sliding the first packet of a pair

Write the pair twist as a difference of two ratios, in multiplicative
notation. Inserting a packet after the first one multiplies each ratio
on the left by the same braid. The second packet may cross the cut at
infinity, so the two ratios need opposite interval formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

def chordTwist (s : ℕ → G) (u v : ℕ) := twist s (min u v) (max u v - min u v)
def bandRatio (s : ℕ → G) (u v p : ℕ) :=
  (chordTwist s v p)⁻¹ * chordTwist s u p
def reverseBand (s : ℕ → G) (u v p q : ℕ) :=
  (bandRatio s u v p)⁻¹ * bandRatio s u v q

theorem chord_le {u v : ℕ} (h : u ≤ v) : chordTwist s u v = twist s u (v-u) := by
  rw [chordTwist,min_eq_left h,max_eq_right h]

theorem chord_ge {u v : ℕ} (h : v ≤ u) : chordTwist s u v = twist s v (u-v) := by
  rw [chordTwist,min_eq_right h,max_eq_left h]

variable (H : Artin s N)
include H

theorem put_chord {i j m u v : ℕ} (h : j+m ≤ N) (ij : i ≤ j)
    (hu : u ≤ N) (hv : v ≤ N) (a : u ≤ i ∨ j+m ≤ u) (b : v ≤ i ∨ j+m ≤ v) :
    MulAut.conj (put s i j m) (chordTwist s u v) = chordTwist s u v := by
  rcases le_total u v with e|e
  · rw [chord_le e,put_fixed H ij h hv a b]
  rw [chord_ge e,put_fixed H ij h hu b a]

theorem ratio_right (u l m p : ℕ) (hp : p ≤ N) (h : u+l+m ≤ p) :
    MulAut.conj (roll s u l m) (bandRatio s u (u+l) p) =
      residual s u m 0 l * bandRatio s (u+m) (u+l+m) p := by
  have f := roll_fixed H u l m u p (by omega) hp (.inl le_rfl) (.inr h)
  have c := nested H (u+m) (p-(u+m)) (u+m+l) (p-(u+m+l)) (by omega) (by omega) (by omega)
  unfold bandRatio
  rw [chord_le (show u+l ≤ p by omega),chord_le (show u ≤ p by omega),
    chord_le h,chord_le (show u+m ≤ p by omega),map_mul,map_inv,f,roll_tail H _ _ _ _ hp h,
    tailRatio,show u+l+m = u+m+l by omega,mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]
  rw [c.inv_right.eq]
  group

theorem ratio_left (p k l m : ℕ) (h : p+k+l+m ≤ N) :
    MulAut.conj (roll s (p+k) l m) (bandRatio s (p+k) (p+k+l) p) =
      residual s (p+k) m 0 l * bandRatio s (p+k+m) (p+k+l+m) p := by
  have c := nested H (p+k) (m+l) (p+k+m) l (by omega) (by omega) (by omega)
  have d := disjoint H (p+k) m (p+k+m) l (by omega) le_rfl
  have e := congrArg Inv.inv (roll_residual H p k l m h)
  simp only [residual,Nat.zero_add,Nat.add_zero,show twist s (p+k) 0 = 1 from rfl,
    mul_one,map_mul,map_inv,roll_twist H _ _ _ h,mul_inv_rev,inv_inv] at e
  unfold bandRatio
  rw [chord_ge (show p ≤ p+k+l by omega),chord_ge (show p ≤ p+k by omega),
    chord_ge (show p ≤ p+k+l+m by omega),chord_ge (show p ≤ p+k+m by omega),
    show p+k+l+m-p = k+m+l by omega,show p+k+m-p = k+m by omega,
    show p+k+l-p = k+l by omega,Nat.add_sub_cancel_left,map_mul,map_inv]
  simp only [residual,Nat.zero_add,Nat.add_zero,show twist s (p+k+m) 0 = 1 from rfl,mul_one]
  apply mul_left_cancel (a := twist s (p+k+m) l)
  rw [e]
  simp only [← mul_assoc]
  rw [d.inv_left.symm.eq,mul_assoc (twist s (p+k) m)⁻¹ (twist s (p+k+m) l),c.symm.eq]
  group

theorem ratio_shift {u v m p : ℕ} (uv : u ≤ v) (h : v+m ≤ N) (hp : p ≤ N)
    (a : p ≤ u ∨ v+m ≤ p) :
    MulAut.conj (put s u v m) (bandRatio s u v p) =
      residual s u m 0 (v-u) * bandRatio s (u+m) (v+m) p := by
  rcases a with l|l
  · have e := ratio_left H p (u-p) (v-u) m (by omega)
    rwa [Nat.add_sub_of_le l,Nat.add_sub_of_le uv] at e
  have e := ratio_right H u (v-u) m p hp (by omega)
  rwa [Nat.add_sub_of_le uv] at e

theorem band_shift {i j m u v p q : ℕ} (h : j+m ≤ N) (a : i ≤ u) (b : u ≤ v)
    (c : v ≤ j) (hp : p ≤ N) (hq : q ≤ N) (ep : p ≤ i ∨ j+m ≤ p) (eq : q ≤ i ∨ j+m ≤ q) :
    MulAut.conj (put s i j m) (reverseBand s u v p q) = reverseBand s (u+m) (v+m) p q := by
  have after (x : ℕ) (hx : x ≤ N) (ex : x ≤ i ∨ j+m ≤ x) :
      MulAut.conj (put s v j m) (bandRatio s u v x) = bandRatio s u v x := by
    unfold bandRatio
    rw [map_mul,map_inv,put_chord H h c (by omega) hx (.inl le_rfl) (by omega),
      put_chord H h c (by omega) hx (.inl b) (by omega)]
  have before (x : ℕ) (hx : x ≤ N) (ex : x ≤ i ∨ j+m ≤ x) :
      MulAut.conj (put s i u m) (bandRatio s (u+m) (v+m) x) =
        bandRatio s (u+m) (v+m) x := by
    unfold bandRatio
    rw [map_mul,map_inv,put_chord H (by omega) a (by omega) hx (.inr (by omega)) (by omega),
      put_chord H (by omega) a (by omega) hx (.inr le_rfl) (by omega)]
  unfold reverseBand
  rw [put_split H a (b.trans c) h,put_split H b c h,map_mul MulAut.conj,MulAut.mul_apply,
    map_mul MulAut.conj,MulAut.mul_apply,map_mul,map_inv,after p hp ep,after q hq eq,
    map_mul,map_inv,ratio_shift H b (by omega) hp (by omega),ratio_shift H b (by omega) hq (by omega),
    mul_inv_rev,mul_assoc,inv_mul_cancel_left,map_mul,map_inv,before p hp ep,before q hq eq]

end CatLib.Frobenius.Disk.Intervals

module

public import CatLib.FusionCategory.Frobenius.BlockSlide
import Mathlib.Tactic.Group

/-! # Twists ending outside an exchange of two packets -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

def tailRatio (s : ℕ → G) (i n q : ℕ) :=
  twist s (i+n) (q-(i+n)) * (twist s i (q-i))⁻¹

theorem conj_fixed {a b : G} (h : Commute b a) : MulAut.conj a b = b := by
  rw [MulAut.conj_apply,h.symm.eq,mul_inv_cancel_right]

variable (H : Artin s N)
include H

theorem run_outer (i n u q : ℕ) (h : q ≤ N) (hu : u ≤ i) (hq : i+n < q) :
    MulAut.conj (run s i n) (twist s u (q-u)) = twist s u (q-u) :=
  conj_fixed (run_commute _ _ fun k l r => twist_local H _ _ k (by omega) (by omega) (by omega))

theorem run_tail (i n q : ℕ) (h : q ≤ N) (hq : i+n < q) :
    MulAut.conj (run s i n) (tailRatio s i n q) =
      tailRatio s (i+1) n q * (wind s i n)⁻¹ := by
  obtain ⟨t,rfl⟩ : ∃ t, q = i+n+1+t := ⟨q-(i+n+1),by omega⟩
  have c : Commute (twist s (i+n+1) t) (run s i n) := by
    refine run_commute _ _ fun k l r => Commute.symm ?_
    exact restrict_twist H _ _ (by omega) _ fun a b d => H.far k a (by omega) (by omega)
  have d : Commute (twist s i (n+t+1)) (wind s i n) := by
    have e := nested H i (n+t+1) i (n+1) (by omega) le_rfl (by omega)
    have f := nested H i (n+t+1) (i+1) n (by omega) (by omega) (by omega)
    rw [show wind s i n = (twist s (i+1) n)⁻¹ * twist s i (n+1) by
      rw [twist.eq_2,inv_mul_cancel_left]]
    exact f.inv_right.mul_right e
  unfold tailRatio
  rw [map_mul,map_inv,run_outer H _ _ _ _ h le_rfl hq,
    show i+n+1+t-(i+n) = t+1 by omega,twist.eq_2 s (i+n) t,map_mul,conj_fixed c,
    run_wind,show i+n+1+t-i = n+t+1 by omega,
    show i+1+n = i+n+1 by omega,show i+n+1+t-(i+n+1) = t by omega,
    show i+n+1+t-(i+1) = n+t by omega]
  simp only [mul_assoc]
  rw [d.inv_left.inv_right.symm.eq,twist.eq_2 s i (n+t)]
  group

theorem residual_wind (i m n : ℕ) (h : i+m+n < N) :
    residual s i m 1 n * wind s (i+m) n = residual s i (m+1) 0 n := by
  have c := wind_twist H (i+m) n n h le_rfl
  simp only [residual,Nat.add_zero,Nat.zero_add,Nat.one_add,twist_one,
    show twist s (i+(m+1)) 0 = 1 from rfl,mul_one]
  rw [twist.eq_2 s (i+m) n,c.symm.eq,mul_assoc,mul_inv_rev]
  simp only [mul_assoc,inv_mul_cancel,mul_one,Nat.add_assoc]

theorem roll_tail (i n m q : ℕ) (h : q ≤ N) (hq : i+n+m ≤ q) :
    MulAut.conj (roll s i n m) (twist s (i+n) (q-(i+n))) =
      twist s i (q-i) * tailRatio s (i+m) n q * (residual s i m 0 n)⁻¹ := by
  induction m with
  | zero =>
    simp only [roll,map_one,MulAut.one_apply,residual_empty,inv_one,mul_one,Nat.add_zero,tailRatio]
    rw [(nested H i (q-i) (i+n) (q-(i+n)) (by omega) (by omega) (by omega)).left_comm,
      mul_inv_cancel,mul_one]
  | succ m ih =>
    have e := residual_slide H i m 0 n (by omega)
    simp only [Nat.add_zero] at e
    rw [roll,map_mul MulAut.conj,MulAut.mul_apply,ih (by omega),map_mul,map_mul,map_inv,
      run_outer H _ _ _ _ h (by omega) (by omega),run_tail H _ _ _ h (by omega),
      MulAut.conj_apply,← e,
      ← residual_wind H i m n (by omega),mul_inv_rev]
    simp only [mul_assoc,Nat.add_assoc]

theorem roll_second (i n m : ℕ) (h : i+n+m ≤ N) :
    MulAut.conj (roll s i n m) (twist s (i+n) m) = twist s i m := by
  have e := roll_tail H i n m (i+n+m) h le_rfl
  rw [Nat.add_sub_cancel_left] at e
  simp only [tailRatio,residual,show i+n+m = i+m+n by omega,
    Nat.add_sub_cancel_left, Nat.sub_self, Nat.add_zero,Nat.zero_add,
    show twist s (i+m+n) 0 = 1 from rfl,show twist s (i+m) 0 = 1 from rfl,
    mul_one,one_mul,show i+m+n-i = m+n by omega] at e
  rw [e]
  group

end CatLib.Frobenius.Disk.Intervals

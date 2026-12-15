module

public import CatLib.FusionCategory.Frobenius.IntervalExchange
import Mathlib.Tactic.Group

/-! # Interchanging consecutive packets of strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

/-- Move the first n strands across the next m, beginning at cut i. -/
def roll (s : ℕ → G) (i n : ℕ) : ℕ → G
  | 0 => 1
  | m+1 => run s (i+m) n * roll s i n m

theorem roll_add (i n m p : ℕ) :
    roll s i n (m+p) = roll s (i+m) n p * roll s i n m := by
  induction p with
  | zero => simp [roll]
  | succ p ih => rw [← Nat.add_assoc,roll,ih,roll,← Nat.add_assoc,mul_assoc]

theorem run_commute {a : G} (i n : ℕ)
    (h : ∀ k, i ≤ k → k < i+n → Commute a (s k)) : Commute a (run s i n) := by
  induction n generalizing i with
  | zero => rw [run]; exact Commute.one_right _
  | succ n ih =>
    rw [run]
    exact (h i le_rfl (by omega)).mul_right (ih _ fun k l r => h k (by omega) (by omega))

theorem roll_commute {a : G} (i n m : ℕ)
    (h : ∀ k, i ≤ k → k+1 < i+n+m → Commute a (s k)) : Commute a (roll s i n m) := by
  induction m with
  | zero => rw [roll]; exact Commute.one_right _
  | succ m ih =>
    rw [roll]
    exact (run_commute _ _ fun k l r => h k (by omega) (by omega)).mul_right
      (ih fun k l r => h k l (by omega))

theorem run_wind (i n t : ℕ) :
    MulAut.conj (run s i n) (wind s (i+n) t) = wind s i (n+t) * (wind s i n)⁻¹ := by
  induction n generalizing i with
  | zero => simp [run,wind]
  | succ n ih =>
    rw [run,show i+(n+1) = i+1+n by omega,Nat.succ_add n t,wind.eq_2 s i (n+t),wind.eq_2 s i n,
      map_mul MulAut.conj, MulAut.mul_apply, ih,MulAut.conj_apply]
    group

variable (H : Artin s N)
include H

theorem run_shift (i n k : ℕ) (h : i+n < N) (lo : i ≤ k) (hi : k+1 < i+n) :
    run s i n * s k = s (k+1) * run s i n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [run]
    by_cases a : i = k
    · subst k
      cases n with
      | zero => omega
      | succ n =>
        rw [run, mul_assoc,mul_assoc (s (i+1)),(far_run H i (i+1+1) n (by omega) (by omega)).symm.eq]
        simp only [← mul_assoc,H.near i (by omega)]
    rw [mul_assoc,ih (i+1) (by omega) (by omega) (by omega),← mul_assoc,
      (H.far i (k+1) (by omega) (by omega)).eq,mul_assoc]

theorem run_twist (i n : ℕ) (h : i+n < N) :
    MulAut.conj (run s i n) (twist s i n) = twist s (i+1) n := by
  have hi : i+n ≤ N := by omega
  have p : Places s (i+1) ((MulAut.conj (run s i n)).toMonoidHom.comp (place H i n hi)) := by
    intro k
    change run s i n * place H i n hi (generator n k) * (run s i n)⁻¹ = _
    rw [placed H i n hi k,run_shift H i n _ h (by omega) (by omega),mul_inv_cancel_right]
    congr 1
    omega
  rw [← (placed H i n hi).twist_map]
  exact p.twist_map

theorem roll_twist (i n m : ℕ) (h : i+n+m ≤ N) :
    MulAut.conj (roll s i n m) (twist s i n) = twist s (i+m) n := by
  induction m with
  | zero => simp [roll]
  | succ m ih =>
    rw [roll,map_mul MulAut.conj,MulAut.mul_apply,ih (by omega),run_twist H _ _ (by omega)]
    rfl

theorem roll_residual (i l n m : ℕ) (h : i+l+n+m ≤ N) :
    MulAut.conj (roll s (i+l) n m) (residual s i l 0 n) = residual s i l m n := by
  induction m with
  | zero => simp [roll]
  | succ m ih =>
    rw [roll,map_mul MulAut.conj,MulAut.mul_apply,ih (by omega),MulAut.conj_apply,
      ← residual_slide H i l m n (by omega)]

end CatLib.Frobenius.Disk.Intervals

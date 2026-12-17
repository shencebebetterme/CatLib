/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:09:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalInfinity

/-! # Moving the final strand across a block of adjacent strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] {s : ℕ → G} {N i n : ℕ}

def pass (s : ℕ → G) (i : ℕ) : ℕ → G
  | 0 => 1
  | n+1 => pass s (i+1) n * s i

theorem wind_split (s : ℕ → G) (i n m : ℕ) :
    wind s i (n+m) = run s i n * wind s (i+n) m * pass s i n := by
  induction n generalizing i with
  | zero => simp [run,pass]
  | succ n ih =>
    rw [Nat.succ_add,wind,ih,run,pass,show i+1+n = i+(n+1) by omega]
    simp only [mul_assoc]

theorem Places.cycle_map {φ : GroupOn (n+1) →* G} (h : Places s i φ) :
    φ (cycle n) = run s i n := by
  induction n generalizing i with
  | zero => rw [cycle,map_one,run]
  | succ n ih =>
    have e := ih h.add
    rw [MonoidHom.comp_apply] at e
    rw [cycle,map_mul,h,e,run]; rfl

variable (H : Artin s N)
include H

theorem run_step (i n k : ℕ) (hn : i+n < N) (hk : k+1 < n) :
    run s i n * s (i+k) = s (i+(k+1)) * run s i n := by
  have hp := placed H i (n+1) (by omega)
  have h := congrArg (place H i (n+1) (by omega))
    (cycle_step (n := n) ⟨k,by omega⟩ hk)
  rw [map_mul,map_mul,hp.cycle_map,hp,hp] at h
  exact h

theorem pass_step (i n k : ℕ) (hn : i+n < N) (hk : k+1 < n) :
    pass s i n * s (i+(k+1)) = s (i+k) * pass s i n := by
  have e : wind s i n = run s i n * pass s i n := by
    simpa only [Nat.add_zero,wind,mul_one] using wind_split s i n 0
  have c := wind_local H i n (i+(k+1)) hn (by omega) (by omega)
  apply mul_left_cancel (a := run s i n)
  rw [← mul_assoc,← mul_assoc,run_step H i n k hn hk,mul_assoc (s (i+(k+1))),← e,c.eq]

theorem run_shift (i n : ℕ) (hn : i+n < N) :
    run s i n * twist s i n * (run s i n)⁻¹ = twist s (i+1) n := by
  let f := (MulAut.conj (run s i n)).toMonoidHom.comp (place H i n (by omega))
  have h : Places s (i+1) f := by
    intro k
    change run s i n * place H i n _ (generator n k) * _ = _
    rw [placed H i n _,run_step H i n _ hn (by omega),mul_inv_cancel_right,
      show i+(k.val+1) = i+1+k.val by omega]
  rw [← (placed H i n (by omega)).twist_map]
  exact h.twist_map

theorem run_comm (i n m : ℕ) (hn : i+n+1+m ≤ N) :
    Commute (run s i n) (twist s (i+n+1) m) := by
  apply restrict_twist H _ _ hn
  intro k hk hk'
  induction n generalizing i with
  | zero => rw [run]; exact Commute.one_left _
  | succ n ih =>
    rw [run]
    exact (H.far _ _ (by omega) (by omega)).mul_left (ih _ (by omega) (by omega) (by omega))

end CatLib.Frobenius.Disk.Intervals

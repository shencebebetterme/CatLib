/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:07:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RollCuts

/-! # Inserting a packet into a longer interval -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

theorem run_join (i n m : ℕ) : run s i (n+m) = run s i n * run s (i+n) m := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add,run,ih,run,show i+1+n = i+(n+1) by omega,mul_assoc]

@[simp] theorem roll_empty (i m : ℕ) : roll s i 0 m = 1 := by
  induction m <;> simp_all [roll,run]

variable (H : Artin s N)
include H

theorem roll_split (i n m p : ℕ) (h : i+n+m+p ≤ N) :
    roll s i (n+m) p = roll s i n p * roll s (i+n) m p := by
  induction p with
  | zero => simp [roll]
  | succ p ih =>
    have c : Commute (roll s i n p) (run s (i+n+p) m) := by
      apply run_commute
      intro k l r
      symm
      exact roll_commute _ _ _ fun t a b => (H.far _ _ (by omega) (by omega)).symm
    rw [roll,ih (by omega),roll,roll,run_join,show i+p+n = i+n+p by omega]
    simp only [mul_assoc,c.left_comm]

/-- Insert a packet of width m at cut i of the interval ending at j. -/
def put (s : ℕ → G) (i j m : ℕ) := roll s i (j-i) m

theorem put_split {i t j m : ℕ} (a : i ≤ t) (b : t ≤ j) (h : j+m ≤ N) :
    put s i j m = put s i t m * put s t j m := by
  unfold put
  rw [show j-i = t-i+(j-t) by omega,roll_split H i (t-i) (j-t) m (by omega),
    Nat.add_sub_of_le a]

theorem put_fixed {i j m u v : ℕ} (a : i ≤ j) (h : j+m ≤ N) (hv : v ≤ N)
    (hu : u ≤ i ∨ j+m ≤ u) (t : v ≤ i ∨ j+m ≤ v) :
    MulAut.conj (put s i j m) (twist s u (v-u)) = twist s u (v-u) :=
  roll_fixed H _ _ _ _ _ (by omega) hv (by omega) (by omega)

theorem put_inside {i j m u v : ℕ} (a : i ≤ u) (b : u ≤ v) (c : v ≤ j) (h : j+m ≤ N) :
    MulAut.conj (put s i j m) (twist s u (v-u)) = twist s (u+m) (v-u) := by
  rw [put_split H a (b.trans c) h,put_split H b c h,map_mul MulAut.conj,MulAut.mul_apply,
    map_mul MulAut.conj,MulAut.mul_apply,put_fixed H c h (by omega) (.inl b) (.inl le_rfl)]
  have e := roll_twist H u (v-u) m (by omega)
  rw [show put s u v m = roll s u (v-u) m from rfl,e]
  simpa only [show v+m-(u+m) = v-u by omega] using
    put_fixed H a (by omega : u+m ≤ N) (by omega : v+m ≤ N)
      (u := u+m) (.inr le_rfl) (.inr (by omega))

theorem put_residual (u l t n m : ℕ) (h : u+l+t+n+m ≤ N) :
    MulAut.conj (roll s (u+l+t) n m) (residual s u l t n) = residual s u l (t+m) n := by
  induction m with
  | zero => simp [roll]
  | succ m ih =>
    rw [roll,map_mul MulAut.conj,MulAut.mul_apply,ih (by omega),MulAut.conj_apply,
      Nat.add_assoc (u+l) t m,← residual_slide H u l (t+m) n (by omega)]
    rfl

/-- The two outside packets of a residual twist keep their endpoints
when a new packet enters the overlap. -/
theorem put_across {i j m u v p q : ℕ} (a : u ≤ v) (b : v ≤ i)
    (c : i ≤ p) (d : p ≤ q) (e : q ≤ j) (h : j+m ≤ N) :
    MulAut.conj (put s i j m) (residual s u (v-u) (p-v) (q-p)) =
      residual s u (v-u) (p+m-v) (q-p) := by
  have fix {k t x y : ℕ} (kt : k ≤ t) (ht : t+m ≤ N) (xk : x ≤ k) (yN : x+y ≤ N)
      (hy : x+y ≤ k ∨ t+m ≤ x+y) :
      MulAut.conj (put s k t m) (twist s x y) = twist s x y := by
    simpa only [Nat.add_sub_cancel_left] using put_fixed H kt ht yN (.inl xk) hy
  have before : MulAut.conj (put s q j m) (residual s u (v-u) (p-v) (q-p)) =
      residual s u (v-u) (p-v) (q-p) := by
    unfold residual
    simp only [map_mul,map_inv]
    repeat rw [fix e h (by omega) (by omega) (.inl (by omega))]
  have after : MulAut.conj (put s i p m) (residual s u (v-u) (p+m-v) (q-p)) =
      residual s u (v-u) (p+m-v) (q-p) := by
    unfold residual
    simp only [map_mul,map_inv]
    repeat rw [fix c (by omega) (by omega) (by omega) (.inr (by omega))]
  have mid := put_residual H u (v-u) (p-v) (q-p) m (by omega)
  rw [show u+(v-u)+(p-v) = p by omega,show p-v+m = p+m-v by omega] at mid
  rw [put_split H c (d.trans e) h,put_split H d e h,map_mul MulAut.conj,MulAut.mul_apply,
    map_mul MulAut.conj,MulAut.mul_apply,before,show put s p q m = roll s p (q-p) m from rfl,
    mid,after]

end CatLib.Frobenius.Disk.Intervals

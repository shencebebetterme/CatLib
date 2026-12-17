/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:11:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrandPass

/-! # Sliding the final block of strands past its left neighbor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G : Type*} [Group G] {s : ℕ → G} {N i n : ℕ}

def cross (s : ℕ → G) (i n : ℕ) : ℕ → G
  | 0 => 1
  | m+1 => pass s i n * cross s (i+1) n m

variable (H : Artin s N)
include H

theorem cross_step (i n m k : ℕ) (hn : i+n+m ≤ N) (hk : k+1 < n) :
    cross s i n m * s (i+m+k) = s (i+k) * cross s i n m := by
  induction m generalizing i with
  | zero => simp [cross]
  | succ m ih =>
    rw [cross,show i+(m+1) = i+1+m by omega,mul_assoc,ih _ (by omega),
      ← mul_assoc,show i+1+k = i+(k+1) by omega,pass_step H i n k (by omega) hk,mul_assoc]

theorem cross_twist (n m k l : ℕ) (hn : n+m ≤ N) (hk : k+l ≤ n) :
    cross s 0 n m * twist s (m+k) l = twist s k l * cross s 0 n m := by
  let a := cross s 0 n m
  let f := (MulAut.conj a).toMonoidHom.comp (place H (m+k) l (by omega))
  have h : Places s k f := by
    intro j
    change a * place H (m+k) l _ (generator l j) * a⁻¹ = _
    have e := cross_step H 0 n m (k+j.val) (by omega) (by omega)
    rw [Nat.zero_add,Nat.zero_add,← Nat.add_assoc] at e
    rw [placed H _ _ _,show a * s (m+k+j.val) = s (k+j.val) * a from e,mul_inv_cancel_right]
  have he := h.twist_map
  change a * place H (m+k) l _ (fullTwist l) * a⁻¹ = _ at he
  rw [(placed H _ _ _).twist_map] at he
  exact (mul_inv_eq_iff_eq_mul.mp he)

omit H in
theorem Places.pass_map {φ : GroupOn (n+1) →* G} (h : Places s i φ) :
    φ (pass (strand (n+1)) 0 n) = pass s i n := by
  suffices ∀ a b, a+b < n+1 → φ (pass (strand (n+1)) a b) = pass s (i+a) b by
    simpa only [Nat.add_zero] using this 0 n (by omega)
  intro a b
  induction b generalizing a with
  | zero => simp [pass]
  | succ b ih =>
    intro hb
    rw [pass,map_mul,ih _ (by omega),strand,dite_eq_left (by omega),h,pass,
      show i+(a+1) = i+a+1 by omega]

end CatLib.Frobenius.Disk.Intervals

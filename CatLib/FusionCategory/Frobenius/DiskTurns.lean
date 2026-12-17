/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:42:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskProduct

/-! # Independent full turns of the four disk frames -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n m l j : ℕ}

def parallel (a : GroupOn n) (b : GroupOn m) : GroupOn (n+m) :=
  front n m a * back n m b

theorem parallel_commute {a a' : GroupOn n} {b b' : GroupOn m}
    (ha : Commute a a') (hb : Commute b b') :
    Commute (parallel a b) (parallel a' b') :=
  ((ha.map _).mul_right (front_back _ _)).mul_left
    ((front_back _ _).symm.mul_right (hb.map _))

namespace TwistProduct

theorem map {g : GroupOn n} (hg : TwistProduct g) (φ : GroupOn n →* GroupOn m)
    (h : ∀ {x}, DiskTwist x → DiskTwist (φ x)) : TwistProduct (φ g) := by
  induction hg with
  | disk d => exact .disk (h d)
  | inv _ ih => rw [map_inv]; exact .inv ih
  | mul _ _ c ih jh => rw [map_mul]; exact .mul ih jh (c.map φ)

theorem parallel_twist {a : GroupOn n} {b : GroupOn m}
    (ha : TwistProduct a) (hb : TwistProduct b) : TwistProduct (parallel a b) :=
  .mul (ha.map _ (front_twist m)) (hb.map _ (back_twist n)) (front_back _ _)

theorem turn (n : ℕ) (i : ℤ) : TwistProduct (fullTwist n ^ i) := by
  have step (k : ℕ) : TwistProduct (fullTwist n ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero,← mul_inv_cancel (fullTwist n)]
      exact .mul (.disk (.full n)) (.inv (.disk (.full n))) (full_central _)
    | succ k ih =>
      rw [pow_succ']
      exact .mul (.disk (.full n)) ih (full_central _)
  cases i with
  | ofNat k => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact step k
  | negSucc k => rw [zpow_negSucc]; exact .inv (step _)

end TwistProduct

def turns (n m l j : ℕ) (s : Fin 4 → ℤ) : GroupOn (n+m+l+j) :=
  parallel (parallel (parallel (fullTwist n ^ s 0) (fullTwist m ^ s 1))
    (fullTwist l ^ s 2)) (fullTwist j ^ s 3)

theorem turns_twist (n m l j : ℕ) (s : Fin 4 → ℤ) : TwistProduct (turns n m l j s) :=
  .parallel_twist (.parallel_twist (.parallel_twist (.turn _ _) (.turn _ _))
    (.turn _ _)) (.turn _ _)

theorem turns_commute (n m l j : ℕ) (s t : Fin 4 → ℤ) :
    Commute (turns n m l j s) (turns n m l j t) := by
  unfold turns
  repeat' first | apply parallel_commute | exact (full_central _).zpow_left _

theorem turns_central (n m l j : ℕ) (s : Fin 4 → ℤ) :
    Commute (loopZero n m l j) (turns n m l j s) ∧
    Commute (loopOne n m l j) (turns n m l j s) := by
  let H := inside (fun _ : Fin n => ()) (fun _ : Fin m => ())
    (fun _ : Fin l => ()) (fun _ : Fin j => ())
  have unit {p : ℕ} (x : GroupOn p) : x ∈ stabilizer (fun _ : Fin p => ()) :=
    show (fun _ : Fin p => ()) ∘ endpointPerm _ x = (fun _ => ()) from rfl
  have central (g : GroupOn (n+m+l+j)) (h : ∀ {x}, x ∈ H → Commute g x) :
      Commute g (turns n m l j s) := by
    simp only [turns,parallel,map_mul]
    exact (((h (.inl ⟨_,.inl ⟨_,.inl ⟨_,unit _,rfl⟩,rfl⟩,rfl⟩)).mul_right
      (h (.inl ⟨_,.inl ⟨_,.inr ⟨_,unit _,rfl⟩,rfl⟩,rfl⟩))).mul_right
      (h (.inl ⟨_,.inr ⟨_,unit _,rfl⟩,rfl⟩))).mul_right (h (.inr ⟨_,unit _,rfl⟩))
  exact ⟨central _ zero_inside,central _ one_inside⟩

end CatLib.Frobenius.Disk

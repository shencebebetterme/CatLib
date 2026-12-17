/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:29:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalOverlap

/-! # The product of two overlapping interval twists

The proof applies to any conjugation-invariant property closed under
inversion and products of commuting elements. Only the interval twists
are required as generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type*} [Group G] (s : ℕ → G) {N : ℕ}

structure Closed (P : G → Prop) : Prop where
  inv : ∀ {x}, P x → P x⁻¹
  mul : ∀ {x y}, P x → P y → Commute x y → P (x*y)
  conj : ∀ {x}, P x → ∀ g, P (g*x*g⁻¹)

variable {s} {P : G → Prop} (H : Artin s N) (K : Closed P)
    (ht : ∀ i n, i+n ≤ N → P (twist s i n))

include K in
private theorem recover (x y z q : G) (hz : P z) (hq : P q)
    (h : P (x⁻¹ * z * y⁻¹ * q)) (zx : Commute z x) (zy : Commute z y)
    (zq : Commute z q) (xq : Commute x q) (yq : Commute y q) : P (x*y) := by
  have h₁ := ((zx.inv_right.mul_right (Commute.refl z)).mul_right zy.inv_right).mul_right zq
  have h₂ := ((xq.symm.inv_right.mul_right zq.symm).mul_right yq.symm.inv_right).mul_right
    (Commute.refl q)
  have h₃ := K.mul (K.mul hz hq zq) (K.inv h) (h₁.mul_left h₂).inv_right
  rw [show z*q*(x⁻¹*z*y⁻¹*q)⁻¹ = y*x by
    simp only [mul_inv_rev,inv_inv,mul_assoc]
    rw [mul_inv_cancel_left,← mul_assoc z y,zy.eq]; group] at h₃
  have h₄ := K.conj h₃ x
  rwa [← mul_assoc,mul_assoc (x*y),mul_inv_cancel,mul_one] at h₄

include H K ht

theorem residual_mem (i l m n : ℕ) (h : i+l+m+n ≤ N) :
    P (residual s i l m n) := by
  induction m with
  | zero =>
    simp only [residual,Nat.add_zero,Nat.zero_add,twist,mul_one]
    have hz := nested H i (l+n) i l (by omega) le_rfl (by omega)
    have hy := nested H i (l+n) (i+l) n (by omega) (by omega) (by omega)
    have he := disjoint H i l (i+l) n (by omega) le_rfl
    exact K.mul (K.mul (K.inv (ht _ _ (by omega))) (ht _ _ (by omega)) hz.symm.inv_left)
      (K.inv (ht _ _ (by omega))) (he.inv_left.mul_left hy).inv_right
  | succ m ih =>
    rw [residual_slide H _ _ _ _ (by omega)]
    exact K.conj (ih (by omega)) _

theorem overlap (i l m n : ℕ) (h : i+l+m+n ≤ N) :
    P (twist s i (l+m) * twist s (i+l) (m+n)) := by
  refine recover K _ _ (twist s i (l+m+n)) (twist s (i+l) m)
    (ht _ _ (by omega)) (ht _ _ (by omega)) (residual_mem H K ht i l m n h) ?_ ?_ ?_ ?_ ?_
  all_goals exact nested H _ _ _ _ (by omega) (by omega) (by omega)

end CatLib.Frobenius.Disk.Intervals

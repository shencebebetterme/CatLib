/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:49:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidMask

/-! # Artin relations after deletion of arbitrary strands -/

@[expose] public section
namespace CatLib.Frobenius.Disk.Mask
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n k : ℕ} (p : Mask n k)

def cross (k a x y : ℕ) := if x = 1 ∧ y = 1 then strand k a else 1

def move (i : ℕ) := cross k (p.count i) (p.bit i) (p.bit (i+1))

variable {i j : ℕ}

theorem switch (hi : i+1 < n) : (p.act (strand n i)).move i = p.move i := by
  rw [move,swap_count _ hi (by omega),swap_left _ hi,swap_right _ hi,move,cross,cross]
  simp only [and_comm]

theorem away (hi : i+1 < n) (h : i+1 < j ∨ j+1 < i) :
    (p.act (strand n i)).move j = p.move j := by
  rw [move,swap_count _ hi (by omega),swap_other _ hi (by omega) (by omega),
    swap_other _ hi (by omega) (by omega)]
  rfl

theorem far (hi : i+1 < j) (hj : j+1 < n) :
    (p.act (strand n j)).move i * p.move j = (p.act (strand n i)).move j * p.move i := by
  rw [away _ hj (.inr hi),away _ (by omega : i+1 < n) (.inl hi)]
  unfold move cross
  split_ifs with h g
  · have a := p.mono (by omega : i+2 ≤ j)
    have b := p.bound (j+2)
    rw [next,next] at a b
    exact ((strand_artin k).far _ _ (by omega) (by omega)).eq
  all_goals simp

private theorem triple {a x y z : ℕ} (le : a+x+y+z ≤ k)
    (u : x = 0 ∨ x = 1) (v : y = 0 ∨ y = 1) (w : z = 0 ∨ z = 1) :
    cross k a y z * cross k (a+y) x z * cross k a x y =
      cross k (a+z) x y * cross k a x z * cross k (a+x) y z := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> rcases w with rfl|rfl <;> simp [cross]
  exact (strand_artin k).near _ (by omega)

theorem near (h : i+2 < n) :
    ((p.act (strand n i)).act (strand n (i+1))).move i *
      (p.act (strand n i)).move (i+1) * p.move i =
    ((p.act (strand n (i+1))).act (strand n i)).move (i+1) *
      (p.act (strand n (i+1))).move i * p.move (i+1) := by
  have a : i+1 < n := by omega
  unfold move
  rw [swap_count _ h (by omega),swap_other (j := i) _ h (by omega) (by omega),swap_left _ h,
    swap_mid _ a,swap_right _ a,swap_other (j := i+2) _ a (by omega) (by omega),
    swap_count _ a (by omega),swap_left _ a]
  rw [swap_mid _ a,swap_right _ a,swap_other (j := i+2) _ a (by omega) (by omega),
    swap_count _ h (by omega),swap_left _ h,swap_other (j := i) _ h (by omega) (by omega),swap_right _ h]
  rw [next p i]
  apply triple _ (p.small _) (p.small _) (p.small _)
  simpa only [next] using p.bound (i+3)

def exchange (k : ℕ) (i : Fin (n-1)) : Equiv.Perm (Mask n k × GroupOn k) :=
  let g := strand n i
  { toFun := fun t => (t.1.act g,t.1.move i * t.2)
    invFun := fun t => (t.1.act g⁻¹,((t.1.act g⁻¹).move i)⁻¹ * t.2)
    left_inv := by intro x; simp [← act_mul,act_one]
    right_inv := by intro x; simp [← act_mul,act_one] }

theorem separated (k : ℕ) (x y : Fin (n-1)) (h : x.val+1 < y.val) :
    exchange k x * exchange k y = exchange k y * exchange k x := by
  apply Equiv.ext
  rintro ⟨p,g⟩
  simp only [Equiv.Perm.mul_apply,exchange,Equiv.coe_fn_mk,← mul_assoc]
  exact Prod.ext (by rw [← act_mul,← act_mul,((strand_artin n).far _ _ h (by omega)).eq])
    (by rw [far _ h (by omega)])

theorem neighboring (k : ℕ) (x y : Fin (n-1)) (h : y.val = x.val+1) :
    exchange k x * exchange k y * exchange k x = exchange k y * exchange k x * exchange k y := by
  apply Equiv.ext
  rintro ⟨p,g⟩
  simp only [Equiv.Perm.mul_apply,exchange,Equiv.coe_fn_mk,← mul_assoc,h]
  exact Prod.ext (by simp only [← act_mul,← mul_assoc,(strand_artin n).near x (by omega)])
    (by rw [near _ (by omega)])

def action (n k : ℕ) : GroupOn n →* Equiv.Perm (Mask n k × GroupOn k) :=
  ArtinBraid.lift (exchange k) (separated k) (neighboring k)

end CatLib.Frobenius.Disk.Mask

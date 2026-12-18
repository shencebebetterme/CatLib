/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:36:00 +08:00
-/
module

public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Tactic

/-! # A finite certificate for cubic squares in the small-house interval -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Cubic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def disc (a b c : ℤ) := a^2*b^2 + 18*a*b*c - 4*b^3 - 4*a^3*c - 27*c^2

private def check : Bool := (List.range 17).all fun a =>
  if 5 ≤ a then (List.range (a^2 / 3 + 1)).all fun b =>
    if 44*a ≤ 363+4*b then (List.range ((1331+44*b-242*a)/8+1)).all fun c =>
      if 0 < c ∧ (12 < a ∨ 48+b < 8*a ∨ 64+4*b < 16*a+c) ∧
          0 < disc a b c ∧ IsSquare (disc a b c) then
        (List.range 33).all fun i =>
          let k := (i : ℤ)-16
          decide ((k^2-b)^2 = 4*c*((a:ℤ)+2*k) → a = 6 ∧ b = 5 ∧ c = 1)
      else true
    else true
  else true

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certificate : check = true := by decide +kernel

/-- A cyclic cubic has square discriminant. The last constraint comes from
a signed sum of pairwise products of the square roots. -/
theorem coefficients (a b c k : ℤ) (lo : 5 ≤ a) (hi : a ≤ 16) (bn : 0 ≤ b)
    (ub : 3*b ≤ a^2) (lb : 44*a ≤ 363+4*b) (cn : 0 < c)
    (cu : 8*c+242*a ≤ 1331+44*b)
    (large : 12 < a ∨ 48+b < 8*a ∨ 64+4*b < 16*a+c)
    (dp : 0 < disc a b c) (ds : IsSquare (disc a b c)) (kl : -16 ≤ k) (ku : k ≤ 16)
    (eq : (k^2-b)^2 = 4*c*(a+2*k)) : a = 6 ∧ b = 5 ∧ c = 1 := by
  lift a to ℕ using by omega
  lift b to ℕ using bn
  lift c to ℕ using by omega
  have r := List.all_eq_true.mp certificate a (List.mem_range.mpr (by omega))
  rw [ite_eq_left (by omega)] at r
  have ub' : 3*b ≤ a^2 := by exact_mod_cast ub
  have s := List.all_eq_true.mp r b (List.mem_range.mpr (by omega))
  rw [ite_eq_left (by omega)] at s
  have t := List.all_eq_true.mp s c (List.mem_range.mpr (by omega))
  rw [ite_eq_left ⟨by omega,by omega,dp,ds⟩] at t
  have v := List.all_eq_true.mp t (k+16).toNat (List.mem_range.mpr (by omega))
  have e : ((k+16).toNat : ℤ)-16 = k := by omega
  dsimp only at v
  rw [e,decide_eq_true_eq] at v
  exact_mod_cast v eq

end CatLib.CyclotomicMean.Cubic

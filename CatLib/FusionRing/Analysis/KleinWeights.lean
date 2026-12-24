/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:54:53 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FiniteGroup
public import Mathlib.Data.ZMod.Basic

/-! # A commutative weighted group algebra with dual Young

The four weights are `1, 2, 2, 16`. Their reciprocals are a positive
combination of the four sign characters, with coefficients
`33/64, 15/64, 15/64, 1/64`. This provides a test of the exact
dual hypothesis in Liu–Palcoux–Wu, Theorem 6.19.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.Klein
open FiniteGroup
open scoped CatLib.FusionBialgebra.FiniteGroup
set_option maxHeartbeats 750000

abbrev Bit := Multiplicative (ZMod 2)
abbrev G := Bit × Bit

def rootMass (i : G) : ℝ :=
  if i.1 = 1 then (if i.2 = 1 then 1 else 2) else (if i.2 = 1 then 2 else 16)

def weights : (fusion G).Weights where
  value := rootMass
  pos i := by unfold rootMass; split_ifs <;> norm_num
  dual i := by
    change rootMass i⁻¹ = rootMass i
    rw [show i⁻¹ = i by revert i; decide]
  unit := rfl

def probability (r : Bool × Bool) : ℝ :=
  if r.1 then (if r.2 then 1/64 else 15/64) else (if r.2 then 15/64 else 33/64)

def parity (r : Bool × Bool) (i : G) : Bool :=
  (r.1 && decide (i.1 ≠ 1)) ^^ (r.2 && decide (i.2 ≠ 1))

def sign (r : Bool × Bool) (i : G) : ℂ := if parity r i then -1 else 1

theorem parity_product (r : Bool × Bool) (i j : G) :
    parity r (i⁻¹*j) = (parity r i ^^ parity r j) := by
  revert r i j
  decide

theorem sign_product (r : Bool × Bool) (i j : G) :
    star (sign r i) * sign r j = sign r (i⁻¹*j) := by
  simp only [sign,parity_product]
  cases parity r i <;> cases parity r j <;> simp

theorem decomposition (i : G) :
    (rootMass i : ℂ)⁻¹ = ∑ r, (probability r : ℂ) * sign r i := by
  by_cases h : i.1 = 1 <;> by_cases k : i.2 = 1 <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,rootMass,probability,sign,parity,h,k]

theorem dualYoung : weights.bialgebra.DualYoung := by
  apply weights.bialgebra.dualYoung_of_positiveDiagonal
  apply weights.bialgebra.positiveDiagonal_group (atom_product weights) probability _ sign
  · intro i j
    rw [weights.bialgebra_weight]
    simp_rw [mul_assoc,sign_product]
    exact decomposition _
  intro r
  unfold probability
  split_ifs <;> norm_num

end CatLib.FusionBialgebra.Klein

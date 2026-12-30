/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:03:54 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.NinthRoot
public import CatLib.Classification.RankFour.IzumiXu.Double.Coordinates

/-! # Coefficients of the reduced rotation and pairing -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Choice
open Ninth
variable (c : Choice)

def parity : ℤ := if c.skew then -1 else 1
def mate (d : Copy) : Copy := if c.first = c.second then 1-d else d
def weight (d : Copy) : ℤ := if d = 0 then 1 else c.parity

theorem mate_involutive (d : Copy) : c.mate (c.mate d) = d := by
  by_cases p : c.first = c.second <;> simp [mate,p]

theorem parity_cast : (c.parity : ℂ) = c.sign := by
  unfold parity sign; split <;> norm_num

theorem parity_square : c.sign ^ 2 = 1 := by
  unfold sign; split <;> norm_num

theorem weight_square (d : Copy) : (c.weight d : ℂ) ^ 2 = 1 := by
  rw [weight]; split
  · norm_num
  · rw [parity_cast,parity_square]

theorem form_apply (hc : c.Valid) (d e : Copy) :
    c.form d e = if c.mate d = e then (c.weight d : ℂ) else 0 := by
  by_cases p : c.first = c.second
  · fin_cases d <;> fin_cases e <;> simp [form,p,hyperbolic,mate,weight,parity_cast]
  have q : c.skew = false := (hc.2 p).1
  simp [form,p,mate,weight,parity,q,Matrix.one_apply]

def spin (z η : ℂ) (d : Copy) := if c.paired then η else phase z (c.index d)

def unitTurn (d : Copy) : Coeff :=
  if c.paired then root else third (c.index d)

def revTurn (d : Copy) : Coeff :=
  if c.paired then inverse else third (-c.index d)

/-- Coefficient of three times the diagonal entry of the rotation. -/
def turn (d : Copy) : Coeff :=
  (const c.parity ⊛ ((1,-1),0)) ⊛ c.unitTurn d

/-- Coefficient of three times the nonzero cup entry divided by the vacuum. -/
def dual (d : Copy) : Coeff :=
  (const (c.parity * c.weight (c.mate d)) ⊛ ((2,1),0)) ⊛ c.revTurn (c.mate d)

variable {z η : ℂ} (p : Roots z η)
include p

theorem value_turn (d : Copy) :
    value z η (c.turn d) = 3 * (c.sign * base z * c.spin z η d) := by
  have a : value z η ((1,-1),0) = 1-z := by simp [value,ground]; ring
  rw [turn,value_times p,value_times p,a,value_const,parity_cast,unitTurn]
  unfold base spin
  split <;> simp only [value_third p,value_root] <;> ring

theorem reverse (d : Copy) : value z η (c.revTurn d) * c.spin z η d = 1 := by
  rw [revTurn,spin]
  split
  · exact value_inverse p
  · rw [value_third p,← p.cubic.phase_add,neg_add_cancel]
    rfl

theorem dual_product (d : Copy) :
    value z η (c.dual d) * (c.weight (c.mate d) *
      (c.sign * base z * c.spin z η (c.mate d))) = 1 := by
  have a : value z η ((2,1),0) = 2+z := by simp [value,ground]
  have b : (2+z)*base z = 1 := by
    have q := p.cubic
    unfold Cubic at q
    rw [base]
    linear_combination -q / 3
  rw [dual,value_times p,value_times p,a,value_const,Int.cast_mul,parity_cast]
  calc
    _ = (c.weight (c.mate d) : ℂ) ^ 2 * c.sign ^ 2 * ((2+z)*base z) *
          (value z η (c.revTurn (c.mate d)) * c.spin z η (c.mate d)) := by ring
    _ = 1 := by rw [c.weight_square,c.parity_square,b,c.reverse p]; norm_num

end Choice

end CatLib.IzumiXu.Classification.Double

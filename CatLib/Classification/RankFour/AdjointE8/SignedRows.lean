/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:22 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Character
import Mathlib.Tactic.LinearCombination

/-! # Signed action on restrictions in the adjoint E₈ category

The four character values are linearly independent over the integers.
Thus the Galois permutation on normalized dimensions of central simples
lifts to a signed permutation of their entire restriction vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
set_option maxHeartbeats 700000

abbrev Row := Fin 4 → ℤ

/-- The integral action on the coefficients of the normalized character. -/
def shift (r : Row) : Row :=
  ![r 0,r 0-r 1,2*r 0-r 1+r 2-2*r 3,r 0-r 1+r 2-r 3]

namespace Character
variable (p : Character)

def value (r : Row) : ℂ := r 0 + r 1 * p.a + r 2 * p.x + r 3 * p.y

theorem value_neg (r : Row) : p.value (-r) = -p.value r := by
  simp only [value,Pi.neg_apply,Int.cast_neg]
  ring

private theorem pair_zero (a b : ℤ) (e : (a : ℂ) + b*p.a = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨σ,h,_,_⟩ := p.move
  have t := congrArg σ e
  rw [map_add,map_mul,map_intCast,map_intCast,h,map_zero] at t
  have n : 1-2*p.a ≠ 0 := by
    intro z
    have u : (1-2*p.a)^2 = 5 := by linear_combination 4*p.aa
    norm_num [z] at u
  have k : (b:ℂ) = 0 := (mul_eq_zero.mp
    (show (b:ℂ)*(1-2*p.a) = 0 by linear_combination t-e)).resolve_right n
  rw [k,zero_mul,add_zero] at e
  exact ⟨Int.cast_eq_zero.mp e,Int.cast_eq_zero.mp k⟩

private theorem y_ne : p.y ≠ 1 + p.a - p.y := by
  intro h
  have e : (2*p.y-1-p.a)^2 = 6+3*p.a := by
    linear_combination 4*p.yy + p.aa - 4*p.ay
  rw [show 2*p.y-1-p.a = 0 by linear_combination h] at e
  have t : p.a = -2 := by linear_combination -e/3
  have g := p.aa
  norm_num [t] at g

theorem value_zero (r : Row) (e : p.value r = 0) : r = 0 := by
  obtain ⟨σ,a,x,y⟩ := p.move
  have s : σ (σ p.a) = p.a := by rw [a,map_sub,map_one,a]; ring
  have t : σ (σ p.y) = 1+p.a-p.y := by rw [y,map_add,map_sub,map_one,x,y]; ring
  unfold value at e
  rw [← p.ay] at e
  have w := congrArg σ (congrArg σ e)
  simp only [map_add,map_mul,map_zero,map_intCast,s,t] at w
  have q : (r 3 : ℂ) + r 2*p.a = 0 :=
    (mul_eq_zero.mp (show ((r 3 : ℂ) + r 2*p.a)*(p.y-(1+p.a-p.y)) = 0 by
      linear_combination e-w)).resolve_right (sub_ne_zero.mpr p.y_ne)
  obtain ⟨u,v⟩ := p.pair_zero _ _ q
  rw [u,v,Int.cast_zero,zero_mul,zero_mul,add_zero,add_zero] at e
  obtain ⟨b,c⟩ := p.pair_zero _ _ e
  funext i
  fin_cases i
  · exact b
  · exact c
  · exact v
  · exact u

theorem injective : Function.Injective p.value := by
  intro r s e
  apply sub_eq_zero.mp
  apply p.value_zero
  simp only [value,Pi.sub_apply,Int.cast_sub] at *
  linear_combination e

/-- The transformation is simultaneous on all rows. -/
theorem normalized :
    ∃ σ : ℂ ≃+* ℂ, ∀ r : Row, σ (p.value r / p.D) = p.value (shift r) / p.D := by
  obtain ⟨σ,a,x,y⟩ := p.move
  let u := 1+p.a+2*p.x+p.y
  have d : u * σ p.D = p.D := by
    simp only [u,D,map_add,map_mul,map_ofNat,a,x,y]
    linear_combination -6*p.aa - 19*p.ax + 5*p.ay - 14*p.xx + 15*p.xy + 11*p.yy
  have ta : u * σ p.a = -p.a-p.x-p.y := by
    rw [a]
    unfold u
    linear_combination -p.aa - 2*p.ax - p.ay
  have tx : u * σ p.x = p.x+p.y := by
    rw [x]
    unfold u
    linear_combination -p.aa - 3*p.ax + p.ay - 2*p.xx + 3*p.xy + 2*p.yy
  have ty : u * σ p.y = -2*p.x-p.y := by
    rw [y]
    unfold u
    linear_combination -p.ax + p.ay - 2*p.xx + p.xy + p.yy
  refine ⟨σ,fun r => ?_⟩
  have v : u * σ (p.value r) = p.value (shift r) := by
    simp only [value,shift,Matrix.cons_val,map_add,map_mul,map_intCast,Int.cast_add,
      Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    change (1+p.a+2*p.x+p.y) * _ = _
    unfold u at ta tx ty
    linear_combination (r 1 : ℂ)*ta + (r 2 : ℂ)*tx + (r 3 : ℂ)*ty
  rw [map_div₀,← v]
  conv_rhs => rw [← d]
  exact (mul_div_mul_left _ _ (left_ne_zero_of_mul (d.trans_ne p.nonzero))).symm

end Character
end CatLib.RankFour.AdjointE8

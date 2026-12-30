/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:41:23 +08:00
-/
module

public import CatLib.Models.IzumiXu.Shape

/-! # Coordinates for bicharacters of C₃ -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

/-- A nontrivial third root of unity, in the convention of the models. -/
def Cubic (z : ℂ) : Prop := z ^ 2 = -1 - z

/-- Powers of the phase indexed by the additive group of order three. -/
def phase (z : ℂ) (i : Group) := ![1,z,z^2] i

variable {z : ℂ}

theorem Cubic.cube (h : Cubic z) : z ^ 3 = 1 := by
  unfold Cubic at h
  linear_combination (z-1) * h

theorem Cubic.ne_zero (h : Cubic z) : z ≠ 0 := by
  intro e
  subst z
  norm_num [Cubic] at h

theorem Cubic.ne_one (h : Cubic z) : z ≠ 1 := by
  intro e
  subst z
  norm_num [Cubic] at h

theorem Cubic.sq_ne (h : Cubic z) : z ^ 2 ≠ z := by
  intro e
  exact h.ne_one (mul_left_cancel₀ h.ne_zero (by rw [mul_one,← pow_two,e]))

theorem Cubic.roots (h : Cubic z) {a : ℂ} (p : a ^ 3 = 1) :
    a = 1 ∨ a = z ∨ a = z ^ 2 := by
  have t : (a-1)*((a-z)*(a-z^2)) = 0 := by
    have c := h.cube
    unfold Cubic at h
    linear_combination p - a * (a-1) * h + (a-1) * c
  simpa only [mul_eq_zero,sub_eq_zero] using t

theorem Cubic.phase_add (h : Cubic z) (a b : Group) :
    phase z (a+b) = phase z a * phase z b := by
  have h₃ : z * z ^ 2 = 1 := by rw [← pow_succ',h.cube]
  have h₄ : z ^ 2 * z ^ 2 = z := by rw [← pow_add,show 2+2 = 3+1 from rfl,pow_succ,h.cube,one_mul]
  fin_cases a <;> fin_cases b <;>
    first | exact (one_mul _).symm | exact (mul_one _).symm |
      exact (pow_two z) | exact h₃.symm | exact (mul_comm _ _ |>.trans h₃).symm |
      exact h₄.symm

theorem Cubic.phase_ne (h : Cubic z) (i : Group) : phase z i ≠ 0 := by
  fin_cases i
  · exact one_ne_zero
  · exact h.ne_zero
  · exact pow_ne_zero _ h.ne_zero

theorem Cubic.phase_inv (h : Cubic z) (i : Group) :
    (phase z i)⁻¹ = phase z (-i) :=
  inv_eq_of_mul_eq_one_right (by rw [← h.phase_add,add_neg_cancel]; rfl)

variable (b : Group → Group → ℂ)
  (zero : ∀ a, b 0 a = 1)
  (symm : ∀ a c, b a c = b c a)
  (add : ∀ a c d, b (a+c) d = b a d * b c d)
include zero symm add

/-- The entry on the generator determines a bicharacter on C₃. -/
theorem pair_eq_phase (a c : Group) : b a c = phase (b 1 1) (a*c) := by
  have zero' (x) : b x 0 = 1 := (symm x 0).trans (zero x)
  have b21 : b 2 1 = b 1 1 ^ 2 := (add 1 1 1).trans (pow_two _).symm
  have b12 := (symm 1 2).trans b21
  have b22 : b 2 2 = b 1 1 := by
    have r : b 1 1 * b 2 1 = 1 := (add 1 2 1).symm.trans (zero 1)
    calc
      b 2 2 = b 1 2 * b 1 2 := add 1 1 2
      _ = b 1 1 * (b 1 1 * b 2 1) := by rw [b12,b21,pow_two,mul_assoc]
      _ = b 1 1 := by rw [r,mul_one]
  fin_cases a <;> fin_cases c <;>
    first | exact zero _ | exact zero' _ | exact b21 | exact b12 | exact b22 | rfl

theorem pair_cubic (sep : ∀ a, (∀ c, b a c = 1) → a = 0) : Cubic (b 1 1) := by
  have ne : b 1 1 ≠ 1 := by
    intro e
    apply (show (1 : Group) ≠ 0 by decide)
    apply sep
    intro c
    rw [pair_eq_phase b zero symm add,e]
    fin_cases c <;> first | rfl | exact one_pow _
  have q := (add 2 1 1).symm.trans (zero 1)
  rw [show b 2 1 = b 1 1 ^ 2 from (add 1 1 1).trans (pow_two _).symm] at q
  unfold Cubic
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination q

end CatLib.IzumiXu.Classification

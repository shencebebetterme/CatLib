/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:58:51 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Weights
public import CatLib.Models.VerlindeTwo.Extremal

/-! # Intertwining all Lusztig divided powers on the level-two channels

Orders below four follow from E and F. At four, each potentially nonzero
matrix entry connects weights −4 and 4, outside the alcove on both sides.
All larger orders vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Weight QuantumGroup Matrix
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]

/-- Intertwining a generator implies intertwining its normalized powers. -/
theorem normalizedPower_intertwines (u : kˣ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I k} {B : Matrix J J k} {T : Matrix I J k}
    (h : A * T = T * B) (n : ℕ) :
    normalizedPower u A n * T = T * normalizedPower u B n := by
  have e : A ^ n * T = T * B ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  rw [normalizedPower,normalizedPower,Matrix.smul_mul,Matrix.mul_smul,e]

variable [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

/-- An order-four divided power connects the two extremal weights of the pair. -/
theorem fourth_support {a b : Weight} {d : RootOperator}
    {p t : BasisIndex a × BasisIndex b} (h : pairDividedPower hq a b d 4 p t ≠ 0) :
    (pairWeight a b p = 4 ∧ pairWeight a b t = -4) ∨
      (pairWeight a b p = -4 ∧ pairWeight a b t = 4) := by
  have hab : ¬(a ≠ vector ∨ b ≠ vector) := by
    intro hne
    rw [pairDividedPower_four_eq_zero hq a b d hne] at h
    exact h rfl
  simp only [not_or,not_not] at hab
  obtain ⟨rfl,rfl⟩ := hab
  cases d <;> simp [vector_raise_four hq,vector_lower_four hq,single_apply] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> decide

variable (a b c : Weight) (d : RootOperator)

theorem fourth_mul_inc : pairDividedPower hq a b d 4 * inc q a b c = 0 := by
  ext p i
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_contra hn
  obtain ⟨he,hi⟩ := mul_ne_zero_iff.mp hn
  have := fourth_support hq he
  have := inc_weight hq hi
  have := basisWeight_bounds c i
  omega

theorem proj_mul_fourth : proj q a b c * pairDividedPower hq a b d 4 = 0 := by
  ext i t
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_contra hn
  obtain ⟨hi,he⟩ := mul_ne_zero_iff.mp hn
  have := fourth_support hq he
  have := proj_weight hq hi
  have := basisWeight_bounds c i
  omega

/-- The level-two channel inclusions intertwine every divided power. -/
theorem inc_dividedPower (n : ℕ) :
    pairDividedPower hq a b d n * inc q a b c = inc q a b c * dividedPower hq c d n := by
  rcases lt_trichotomy n 4 with hn | rfl | hn
  · rw [pairDividedPower_of_lt hq a b d hn,dividedPower]
    exact normalizedPower_intertwines _ (inc_intertwines hq a b c d.gen) _
  · rw [fourth_mul_inc,dividedPower_eq_zero hq c d (by decide),Matrix.mul_zero]
  · rw [pairDividedPower_eq_zero hq a b d hn,dividedPower_eq_zero hq c d (by omega),
      Matrix.zero_mul,Matrix.mul_zero]

/-- The level-two channel projections intertwine every divided power. -/
theorem proj_dividedPower (n : ℕ) :
    proj q a b c * pairDividedPower hq a b d n = dividedPower hq c d n * proj q a b c := by
  rcases lt_trichotomy n 4 with hn | rfl | hn
  · rw [pairDividedPower_of_lt hq a b d hn,dividedPower]
    exact (normalizedPower_intertwines _ (proj_intertwines hq a b c d.gen).symm _).symm
  · rw [proj_mul_fourth,dividedPower_eq_zero hq c d (by decide),Matrix.zero_mul]
  · rw [pairDividedPower_eq_zero hq a b d hn,dividedPower_eq_zero hq c d (by omega),
      Matrix.zero_mul,Matrix.mul_zero]

end CatLib.VerlindeTwo

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:34:06 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.PowerTrace
public import CatLib.NumberTheory.IntegralBinomial
import Mathlib.Tactic.Ring

/-!
# Integer dimensions in symmetric fusion categories

The trace of the alternating projector on `X^⊗n` is `choose (dim X) n`.
It is the dimension of an actual direct summand, hence an algebraic integer.
Applying the binomial criterion gives `dim X ∈ ℤ`, including negative values.
See Etingof et al., *Tensor Categories*, §9.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]
  [SymmetricCategory C] (X : C)

local notation "r" => symmetricRibbon C
local notation "tr" => ribbonTrace k (r)

/-- The exterior power has dimension `d(d-1)⋯(d-n+1)/n!`, with `d = dim X`. -/
theorem trace_antisymmetrizer (n : ℕ) :
    (tr) _ (antisymmetrizer k X n) = Ring.choose (symmetricDimension k X) n := by
  induction n with
  | zero =>
    rw [Ring.choose_zero_right]
    simp only [antisymmetrizer, InvolutiveCrossing.projector, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, InvolutiveCrossing.sum, InvolutiveCrossing.power, ribbonTrace_tensorUnit]
  | succ n ih =>
    refine ((symmetry_traceRules k X).neg.projector_succ (𝟙_ C) n).trans ?_
    rw [show (tr) _ ((tensorCrossing X).neg.projector (𝟙_ C) k n) = _ from ih, mul_neg_one,
      ← sub_eq_add_neg, div_mul_eq_mul_div, ← choose_step]
    have nz : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact mul_div_cancel_left₀ _ nz

/-- The symmetric power has dimension `d(d+1)⋯(d+n-1)/n!`. -/
theorem trace_symmetrizer (n : ℕ) :
    (tr) _ (symmetrizer k X n) = Ring.multichoose (symmetricDimension k X) n := by
  induction n with
  | zero =>
    rw [Ring.multichoose_zero_right]
    simp only [symmetrizer, InvolutiveCrossing.projector, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, InvolutiveCrossing.sum, InvolutiveCrossing.power, ribbonTrace_tensorUnit]
  | succ n ih =>
    refine ((symmetry_traceRules k X).projector_succ (𝟙_ C) n).trans ?_
    rw [show (tr) _ ((tensorCrossing X).projector (𝟙_ C) k n) = _ from ih, mul_one]
    let d := symmetricDimension k X
    have h := choose_step (-d) n
    rw [Ring.choose_neg', Ring.choose_neg', Nat.cast_succ, Int.negOnePow_succ,
      Units.neg_smul, mul_neg, show -d - (n : k) = -(d + n) by ring, neg_mul,
      neg_inj, mul_smul_comm, mul_smul_comm] at h
    have e := (MulAction.injective (Int.negOnePow (n : ℤ))) h
    have nz : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    change (d + n) / _ * _ = Ring.multichoose d _
    rw [div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ nz]

/-- The image of the antisymmetrizer realizes the binomial coefficient as
the symmetric dimension of an object, without choosing a splitting in advance. -/
theorem exists_exterior_dimension (n : ℕ) :
    ∃ Y : C, symmetricDimension k Y = Ring.choose (symmetricDimension k X) n := by
  rw [← trace_antisymmetrizer]
  obtain ⟨Y, h⟩ := pivotalTrace_idempotent_eq_dimension k (r).toBraidingTwist.toPivotal
    (antisymmetrizer k X n) ((tensorCrossing X).neg.projector_idempotent _ _ _)
  exact ⟨Y, h.symm⟩

/-- The signed categorical dimension for the identity twist belongs to `ℤ`. -/
theorem symmetricDimension_int [IsAlgClosed k] :
    ∃ z : ℤ, symmetricDimension k X = z := by
  apply intCast_of_integral_choose
  intro n
  obtain ⟨Y, h⟩ := exists_exterior_dimension k X n
  rw [← h]
  exact pivotalDimension_isIntegral k _ _

end CatLib.FusionCenter

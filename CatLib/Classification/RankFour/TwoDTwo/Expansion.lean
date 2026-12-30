/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:48:03 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Vacant

/-! # Resolving the empty slots of each scalar pentagon

The nonempty terms are summed over the four channels. For the two
off-diagonal pairings, the unique nonzero term has the partner index.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


theorem sum_mate_left (M : Matrices) (t : ℂ) (a : Copy) (f : Copy → ℂ) :
    (∑ i, if M.mate t i = a then f i else 0) = f (M.mate t a) := by
  classical
  simp_rw [M.mate_eq t]
  simp

theorem sum_mate_right (M : Matrices) (t : ℂ) (a : Copy) (f : Copy → ℂ) :
    (∑ i, if a = M.mate t i then f i else 0) = f (M.mate t a) := by
  simpa only [eq_comm] using M.sum_mate_left t a f

theorem sum_when (p : Prop) [Decidable p] (f : Copy → ℂ) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases h : p <;> simp [h]

/-- Expand the four-copy and vacuum summands after specializing a pentagon. -/
macro "expand_slots " s:ident " at " w:ident : tactic => `(tactic|
  simp only [Fintype.sum_option,($s).turn_some,($s).turn_zero,turn_none,inside_none,inside_step,
    step_none,step_mark,mark_left,mark_right,($s).laws.invalid_left,($s).laws.invalid_right,
    ($s).laws.invalid_in,($s).laws.invalid_out,($s).laws.invalid_row,($s).laws.invalid_column,vacuum,
    ($s).row_eq,($s).column_eq,($s).rotation_eq,full,Option.some_ne_none,reduceCtorEq,Option.some.injEq,
    true_and,and_true,and_false,false_and,ite_true,ite_false,ite_self,ite_mul,mul_ite,
    mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,mate_mate,
    sum_mate_left,sum_mate_right,sum_when] at $w:ident)

end CatLib.RankFour.TwoDTwo.Matrices

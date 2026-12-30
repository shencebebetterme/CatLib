/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:41:58 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Metric
public import CatLib.Models.RankFour.SPrime.Models
public import CatLib.FusionCategory.Matrix.Unitary

/-! # A unitary realization of the even part of S′ -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime
open Symbols Symbols.Cycl
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace Metric

def lengthSq (a b c : Label) : ℝ :=
  (weight a b c).a + (weight a b c).b * Real.sqrt 2

theorem positive (a b c : Label) : 0 < lengthSq a b c := by
  unfold lengthSq weight
  split <;> norm_num <;> positivity

theorem eval_weight (a b c : Label) : eval root (weight a b c) = ↑(lengthSq a b c) := by
  simp only [lengthSq,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,← real_part]
  unfold weight
  split <;> norm_num [eval] <;> ring

def scale (a b c : Label) : ℂˣ :=
  Units.mk0 (↑(Real.sqrt (lengthSq a b c)) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (positive a b c)).ne')

theorem scale_sq (a b c : Label) :
    conj (scale a b c : ℂ) * (scale a b c : ℂ) = eval root (weight a b c) := by
  rw [eval_weight,scale,Units.val_mk0,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (positive _ _ _).le]

theorem unital : FSymbol.UnitalGauge 0 scale := by
  intro a
  have h : ∀ i : Label, weight 0 i i = ⟨1,0,0,0⟩ ∧ weight i 0 i = ⟨1,0,0,0⟩ := by decide
  constructor <;> apply Units.ext <;> simp [scale,lengthSq,(h a).1,(h a).2]

end Metric
open CatLib.RankFour.SPrime.Metric

/-- The associator at the chosen primitive eighth root in orthonormal bases. -/
def unitaryRealization : FusionTable.UnitaryRealization.{1,0} Model.evenPartSPrime.table_laws := by
  let z : Phase := ⟨root,root_four⟩
  exact ((coherent root_four).rescale unital).realizationOfTable
    _ (Equiv.refl _) (FreeInvolution.table_entry true)
    ((coherent root_four).rigid_rescale Model.evenPartSPrime.dual (by intro i; fin_cases i <;> rfl)
      (by decide) (TensorModel.zigzag z) (TensorModel.vacuum z) (TensorModel.inverse_vacuum z) unital)
    (FSymbol.gaugeInverse_eq_star scale _ scale_sq weighted)

end CatLib.RankFour.SPrime

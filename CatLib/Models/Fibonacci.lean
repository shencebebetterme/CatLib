/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.Fibonacci.Category
public import CatLib.Models.Fibonacci.ModularData
public import CatLib.FusionCategory.FusionChannels.Ribbon
public import CatLib.FusionCategory.FusionChannels.Modularity
public import CatLib.Models.Fibonacci.Fusion

/-! # The Fibonacci modular fusion category

The files in `Fibonacci/` give the symbols, their coherence equations, the category
and its simple tensor products, and the numerical modular data. Here the trace
computes the categorical S-matrix on the vacuum and `τ`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory

namespace CatLib.Fibonacci

open Label

theorem crossing_eq (X Y : Category) :
    (β_ X Y).hom = channels.crossingHom R X Y := rfl

theorem twist_dual (a b : Label) (h : channels.allows a b channels.unit) : twist a = twist b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- The complex Fibonacci category with its unitary ribbon twist. -/
def ribbon : RibbonStructure Category :=
  recoupling.ribbon R twist crossing_eq channels_symmetric balancing twist_dual

/-- The vacuum-channel exchange cancels the twist in a closed Fibonacci ribbon. -/
theorem twist_mul_R (a : Label) : (twist a : ℂ) * R a a vacuum = 1 := by
  cases a <;> simp [twist, R, braiding, allowed, q_ne_zero]

/-- Closing a simple Fibonacci ribbon gives dimension one or the positive golden ratio. -/
theorem trace_line (a : Label) :
    (ribbon.trace (𝟙 (show Category from GradedVec.line ℂ a))).asHom =
      dimension a • 𝟙 (𝟙_ Category) := by
  exact recoupling.ribbon_trace_line_of_vacuum R twist crossing_eq channels_symmetric
    balancing twist_dual a (by cases a <;> rfl) (dimension a) (dimension_mul_F a) (twist_mul_R a)

theorem R_eq_zero_of_forbidden (a b c : Label) (h : ¬ channels.allows a b c) : R a b c = 0 := by
  change ¬ allowed a b c at h
  simp [R, braiding, h]

/-- In the simple basis `(1, τ)`, the categorical S-matrix has rows
`(1, φ)` and `(φ, -1)`. -/
theorem sMatrix_eq :
    (ribbon.sMatrix ℂ).submatrix (GradedVec.simpleClassEquiv ℂ) (GradedVec.simpleClassEquiv ℂ) = S :=
  recoupling.sMatrix_eq_of_line_traces ribbon R channels_symmetric crossing_eq R_eq_zero_of_forbidden
    dimension trace_line S S_eq_braiding_sum

/-- The complex Fibonacci fusion category is modular. -/
theorem modular : ribbon.IsModular ℂ :=
  recoupling.isModular_of_line_traces ribbon R channels_symmetric crossing_eq R_eq_zero_of_forbidden
    dimension trace_line S S_eq_braiding_sum S_det_ne_zero

end CatLib.Fibonacci

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.Ising.Category
public import CatLib.Models.Ising.ModularData
public import CatLib.FusionCategory.FusionChannels.Ribbon
public import CatLib.FusionCategory.FusionChannels.Modularity
public import CatLib.Models.Ising.Fusion

/-! # The Ising modular fusion category

The ribbon trace on the spin line is its positive dimension `√2`. The full
S-matrix is obtained by taking the trace of the double braiding on the fusion
channels. Its nonzero determinant proves modularity in the sense of EGNO.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.Ising

theorem crossing (X Y : Category) : (β_ X Y).hom = channels.crossingHom braiding X Y := rfl

theorem twist_self_dual (a b : Label) (h : channels.allows a b channels.unit) :
    twist a = twist b := by
  have hab : a = b := of_decide_eq_true ((selfDual a b).symm.trans h)
  rw [hab]

/-- The unitary Ising ribbon structure, with spin twist `exp(πi/8)`. -/
def ribbon : RibbonStructure Category :=
  recoupling.ribbon braiding twist crossing channels_symmetric balancing twist_self_dual

/-- Ribbon closure of the identity on a simple line gives its stated dimension. -/
theorem trace_line (a : Label) :
    (ribbon.trace (𝟙 (show Category from GradedVec.line ℂ a))).asHom =
      dimension a • 𝟙 (𝟙_ Category) := by
  exact recoupling.ribbon_trace_line_of_vacuum braiding twist crossing channels_symmetric
    balancing twist_self_dual a ((selfDual a a).trans (by simp)) (dimension a)
    (dimension_mul_F a) (twist_vacuum_exchange a)

theorem braiding_zero (a b c : Label) (h : ¬ channels.allows a b c) : braiding a b c = 0 :=
  not_ne_iff.mp (mt (braiding_supported a b c).1 h)

/-- The categorical S-matrix in the order unit, fermion, spin. -/
theorem sMatrix_eq :
    (ribbon.sMatrix ℂ).submatrix (GradedVec.simpleClassEquiv ℂ) (GradedVec.simpleClassEquiv ℂ) = S :=
  recoupling.sMatrix_eq_of_line_traces ribbon braiding channels_symmetric crossing
    braiding_zero dimension trace_line S S_eq_braiding_sum

/-- The braided fusion category of Ising lines is modular. -/
theorem modular : ribbon.IsModular ℂ :=
  recoupling.isModular_of_line_traces ribbon braiding channels_symmetric crossing
    braiding_zero dimension trace_line S S_eq_braiding_sum S_det_ne_zero

end CatLib.Ising

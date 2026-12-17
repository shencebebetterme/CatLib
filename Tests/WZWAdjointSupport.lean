/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:57:28 +08:00
-/
import CatLib.Modular.WZW.AdjointSupport
import CatLib.Modular.WZW.TypeE8Square

/-! # Monodromy and outer blocks -/

noncomputable section
open CatLib CatLib.WZW DynkinType CategoryTheory MonoidalCategory Limits
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts LongestAction.projectedTensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

variable {k : ℕ} (h : E₈.LongestAction k) (hk : 3 ≤ k)
    (a : Weight E₈ k)
local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian
local notation "b" => TypeE8.adjoint (le_trans (by decide) hk)

example (hz : a.WallSummandsVanish (le_trans (by decide) hk) (b)) :
    simpleSupport h.survivingSupport
      (h.projected a (h.dimension_nonzero a) ⊗ h.projected (b) (h.dimension_nonzero (b))) :=
  h.surviving_adjoint_support (le_trans (by decide) hk) a (b) rfl (TypeE8.adjoint_retract hk) hz

#print axioms monodromy_square_scalar
#print axioms BraidingTwist.zero_of_square
#print axioms LongestAction.projection_zero_of_killed
#print axioms LongestAction.projected_outer_twist
#print axioms LongestAction.adjoint_top_vanish
#print axioms LongestAction.adjoint_top_vanish_of
#print axioms LongestAction.surviving_adjoint_support_of
#print axioms LongestAction.surviving_adjoint_support

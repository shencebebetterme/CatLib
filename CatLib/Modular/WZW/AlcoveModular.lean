/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:05:08 +08:00
-/
module

public import CatLib.Modular.WZW.SurvivingModular
public import CatLib.Modular.WZW.VacuumExtensions
public import CatLib.Modular.WZW.FirstWallSteps

/-! # The full alcove without a Weyl character assumption

All alcove labels survive and the unnormalized Hopf matrix is invertible.
Tensor closure yields a modular category indexed by the entire alcove.
In types A and C only vanishing of dimensions on the first wall is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
attribute [local instance] LongestAction.projectedTensorCategory
variable {t : DynkinType} {k : ℕ}

namespace LongestAction
variable (h : t.LongestAction k)

/-- Every alcove label has a simple representative in the trace quotient. -/
abbrev alcoveLine (a : Weight t k) := h.projected a (h.dimension_nonzero a)

def alcoveClasses : Weight t k ↪ SimpleClass h.AmbientQuotient :=
  h.projectedLabels (Function.Embedding.refl _) h.dimension_nonzero

theorem alcoveHopf_isUnit :
    IsUnit (Matrix.of fun a b : Weight t k => h.dimension a * b.actualCharacter a) :=
  h.actualHopfMatrix_isUnit h.dimension_nonzero

theorem alcove_hopfLink (a b : Weight t k) :
    (h.projectedRibbon.trace (doubleBraiding (h.alcoveLine a) (h.alcoveLine b)).hom).asHom =
      (h.dimension a * b.actualCharacter a) • 𝟙 (𝟙_ h.AmbientQuotient) :=
  h.surviving_hopfLink ⟨a,h.dimension_nonzero a⟩ ⟨b,h.dimension_nonzero b⟩

theorem survivingClosed_zero (g : t.LongestAction 0) : g.SurvivingClosed := by
  intro a b
  exact g.surviving_bounded_support a b (Nat.add_le_add a.val.property b.val.property)

namespace SurvivingClosed
variable {h} (hc : h.SurvivingClosed)

local instance (priority := high) : Abelian hc.Supported := hc.ribbonFusion.abelian

abbrev alcoveLine (a : Weight t k) := hc.line ⟨a,h.dimension_nonzero a⟩

def alcoveLabels : Weight t k ≃ SimpleClass hc.Supported := hc.fullLabels h.dimension_nonzero

def alcoveLineIso (a : Weight t k) : (hc.alcoveLabels a).rep ≅ hc.alcoveLine a :=
  hc.lineIso ⟨a,h.dimension_nonzero a⟩

theorem alcoveLabels_vacuum : hc.alcoveLabels (Weight.vacuum t k) = fusionUnitClass ℂ :=
  hc.fullLabels_vacuum h.dimension_nonzero

theorem alcoveTrace (a : Weight t k) :
    ((RibbonCategory.ribbon (C := hc.Supported)).trace (𝟙 (hc.alcoveLine a))).asHom =
      h.dimension a • 𝟙 (𝟙_ hc.Supported) :=
  hc.trace_line ⟨a,h.dimension_nonzero a⟩

theorem alcoveTwist (a : Weight t k) :
    (RibbonCategory.ribbon (C := hc.Supported)).θ.hom.app (hc.alcoveLine a) =
      a.twist • 𝟙 (hc.alcoveLine a) :=
  hc.twist_line ⟨a,h.dimension_nonzero a⟩

theorem alcove_sMatrix (a b : Weight t k) :
    (RibbonCategory.ribbon (C := hc.Supported)).sMatrix ℂ (hc.alcoveLabels a) (hc.alcoveLabels b) =
      h.dimension a * b.actualCharacter a :=
  hc.fullLabels_sMatrix h.dimension_nonzero a b

end SurvivingClosed
end LongestAction

variable {hk : 1 ≤ k} {n : ℕ}

/-- The type A constructor at positive level, assuming only first-wall vanishing. -/
@[instance_reducible] def modular_A {hn : 1 ≤ n} (hz : (A n hn).FirstWallVanishing k hk) :
    ModularTensorCategory ℂ (((A n hn).longestAction k).survivingClosed_A hk hz).Supported :=
  (((A n hn).longestAction k).survivingClosed_A hk hz).modular

/-- The type C constructor at positive level, assuming only first-wall vanishing. -/
@[instance_reducible] def modular_C {hn : 2 ≤ n} (hz : (C n hn).FirstWallVanishing k hk) :
    ModularTensorCategory ℂ (((C n hn).longestAction k).survivingClosed_C hk hz).Supported :=
  (((C n hn).longestAction k).survivingClosed_C hk hz).modular

/-- At level zero the level bound proves closure for every type. -/
@[instance_reducible] def modular_zero (t : DynkinType) :
    ModularTensorCategory ℂ (t.longestAction 0).survivingClosed_zero.Supported :=
  (t.longestAction 0).survivingClosed_zero.modular

end CatLib.WZW.DynkinType

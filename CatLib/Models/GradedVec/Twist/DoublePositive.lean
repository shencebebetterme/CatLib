/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:28:19 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleRibbon
public import CatLib.FusionCategory.Dimension.GaussTransfer
public import CatLib.Modular.DataEquiv

/-! # The positive ribbons of a twisted group double and its graded center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
  TwistedGradedVec.braidedFusionCenter
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [Fintype G] {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]

namespace TwistedGradedVec

theorem centerRibbon_positive {ω : G → G → G → ℂˣ} (h : IsAssociatorCocycle ω) :
    PositiveRibbon (centerRibbon h) := by
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_sum,
    ← fpDim_center_underlying (k := ℂ) i.rep,TwistedGradedVec.fpDim_eq_sum]
  simp

theorem centerRibbon_perron {ω : G → G → G → 𝕜ˣ} (h : IsAssociatorCocycle ω) :
    IntegralPerronRibbon 𝕜 (centerRibbon h) := by
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver,centerDimension_eq_sum,
    ← fpDim_center_underlying (k := 𝕜) i.rep,TwistedGradedVec.fpDim_eq_sum]
  simp only [← Nat.cast_sum]
  exact ⟨_,rfl,rfl⟩

end TwistedGradedVec

namespace TwistedDouble
open TwistedGradedVec
attribute [local instance] braidedFusionRep
variable {ω : G → G → G → ℂˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The ribbon with ordinary vector-space dimensions on the representations. -/
def repRibbon : RibbonStructure (Rep h n) := (integral h n).perronRibbon.choose

theorem repRibbon_positive : PositiveRibbon (repRibbon h n) := by
  intro i
  obtain ⟨m,e,t⟩ := (integral h n).perronRibbon.choose_spec i
  rw [e,Complex.ofReal_natCast]
  exact t

/-- The two positive presentations match the vacuum, S and T simultaneously. -/
def centerData : ModularDataEquiv ℂ (centerRibbon h) (repRibbon h n) :=
  (centerRibbon_positive h).modularDataEquiv (repRibbon_positive h n) (centerComparison h n)

theorem repRibbon_modular : (repRibbon h n).IsModular ℂ :=
  (centerData h n).toSMatrixEquiv.modular_iff.mp (centerRibbon_modular h)

end TwistedDouble
end CatLib

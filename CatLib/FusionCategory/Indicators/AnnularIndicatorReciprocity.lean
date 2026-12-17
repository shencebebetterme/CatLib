/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:59:03 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.AnnularReciprocity
public import CatLib.FusionCategory.Indicators.AnnularPositiveBlock
public import CatLib.FusionCategory.Indicators.IndicatorWindingSymmetry

/-! # Positive-degree reciprocity of generalized indicators -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)

include hs in
/-- The two winding traces on the positive half-plane are related by the
normalized Hopf matrix with the dual external color. -/
theorem annular_indicator_reciprocity_of_le (Y : C) (a b : ℕ) (h : a ≤ b) (i : L) :
    (centerNormalizedS p r *ᵥ fun j => generalizedIndicator p r ht j Y a (-((b+1:ℕ):ℤ))) i =
      generalizedIndicator p r ht (fusionDualClass ℂ i) Y b ((a+1:ℕ):ℤ) := by
  classical
  let e : (i.repᘁ : Center C) ≅ (fusionDualClass ℂ i).rep :=
    (@SimpleClass.repOfIso _ _ _ (i.repᘁ : Center C) (simple_rightDual ℂ i.rep)).symm
  change ∑ _, _ = _
  rw [annular_word_trace_reciprocity p hs r ht Y a b i,annularTransferLeftLinear_word p r ht Y a b h,
    trace_centralRotation_pow_iso p r ht e]
  simp only [generalizedIndicator,zpow_natCast,Units.val_pow_eq_pow_val]
  rfl

end CatLib.FusionCenter

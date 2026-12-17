/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:06:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CenterSplitting
public import CatLib.FusionCategory.Frobenius.ProjectiveTriangle
public import CatLib.FusionCategory.Frobenius.RemainingBraids
public import CatLib.FusionCategory.Sphericalization.PositivePivot

/-! # Testing braid splitting on spherical centers

It suffices to test the three-strand action in a Drinfeld center, with
either integral dimensions or nonintegral global dimension. For a
weakly integral category the integral part of its Deligne square has
a positive spherical pivot, so the integral tests apply to its center.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open CategoryTheory MonoidalCategory FusionCenter Disk.Slots DeligneTensorProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.center centerRigid
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

local instance centerBraided {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] :
    BraidedFusionCategory ℂ (Center C) := BraidedFusionCategory.ofExisting ℂ _

/-- In the weakly integral case only integral centers remain. -/
def RemainingCenterBraids : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical),
    letI := SimpleClass.fintype ℂ (Center C)
    (IsIntegralFusion (C := C) ℂ ∨ ¬ IsWeaklyIntegralFusion (C := C) ℂ) →
    (IsIntegralFusion (C := Center C) ℂ ∨ ¬ IsWeaklyIntegralFusion (C := Center C) ℂ) →
    ¬ IsGroupTheoreticalFusion ℂ C → ¬ IsNilpotentFusion C →
    5 ≤ ribbonTwistLevel (ribbonCenterOfSpherical ℂ p hs) →
    ¬ IsGroupTheoreticalFusion ℂ (Center C) → ¬ IsNilpotentFusion (Center C) →
    RemainingBlockTraces (Center C)

variable (inj : OrderedBoundary) (h : RemainingCenterBraids)
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]

include inj h in
private theorem descend_center [Fintype (SimpleClass C)] (p : PivotalStructure C)
    (hs : p.IsSpherical) (base : IsIntegralFusion (C := C) ℂ ∨ ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (cen : IsIntegralFusion (C := Center C) ℂ ∨ ¬ IsWeaklyIntegralFusion (C := Center C) ℂ) :
    PureSplitting C := by
  by_cases gt : IsGroupTheoreticalFusion ℂ C
  · exact group_theoretical_pure_splitting gt
  by_cases nil : IsNilpotentFusion C
  · exact nilpotent_pure_splitting nil
  apply pure_of_center
  let := SimpleClass.fintype ℂ (Center C)
  let r := ribbonCenterOfSpherical ℂ p hs
  by_cases g : IsGroupTheoreticalFusion ℂ (Center C)
  · exact group_theoretical_pure_splitting g
  by_cases t : IsNilpotentFusion (Center C)
  · exact nilpotent_pure_splitting t
  rcases le_or_gt 5 (ribbonTwistLevel r) with hi|lo
  · exact (pure_iff_three _ r inj.colored).mpr
      ((three_iff_remaining_traces r).mpr (h C p hs base cen gt nil hi g t))
  exact pure_through_four r (centerRibbon_isModular p hs) (by omega)

include inj h in
theorem RemainingCenterBraids.integral (int : IsIntegralFusion (C := C) ℂ) :
    PureSplitting C := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨p,⟨hs,_⟩,_⟩ := int.isWeaklyIntegral.existsUnique_positivePivot
  exact descend_center inj h p hs (.inl int) (.inl (integral_center int))

include inj h in
theorem RemainingCenterBraids.weak (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    PureSplitting C := by
  apply pure_of_integral_part weak
  intro
  let : BraidedFusionCategory ℂ (FusionProduct ℂ C C) := BraidedFusionCategory.ofExisting ℂ _
  let S := integralClasses ℂ (FusionProduct ℂ C C)
  let := S.fusionCategory
  let : BraidedFusionCategory ℂ S.Category := BraidedFusionCategory.ofExisting ℂ _
  exact braid_iff_pure.mpr (h.integral inj (C := S.Category)
    (integral_part_integral (C := FusionProduct ℂ C C)))

include inj h in
theorem RemainingCenterBraids.spherical (p : PivotalStructure C) (hs : p.IsSpherical) :
    PureSplitting C := by
  let := SimpleClass.fintype ℂ C
  by_cases w : IsWeaklyIntegralFusion (C := C) ℂ
  · exact h.weak inj w
  by_cases z : IsWeaklyIntegralFusion (C := Center C) ℂ
  · exact pure_of_center (h.weak inj z)
  exact descend_center inj h p hs (.inr w) (.inr z)

include inj in
theorem pureBraids_iff_remaining_centers : PureBraids ↔ RemainingCenterBraids := by
  constructor
  · intro b C _ _ _ p hs
    let := SimpleClass.fintype ℂ (Center C)
    exact fun _ _ _ _ _ _ _ => (three_iff_remaining_traces (ribbonCenterOfSpherical ℂ p hs)).mp
      (fun X S _ => b (Center C) X S 3)
  intro t
  apply pureBraids_iff_modular.mpr
  intro M _ _ r _ X S _ n _
  exact t.spherical inj r.toBraidingTwist.toPivotal r.isSpherical X S n

end CatLib.Frobenius.External

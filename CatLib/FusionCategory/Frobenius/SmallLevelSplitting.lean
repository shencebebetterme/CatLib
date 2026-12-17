/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:24:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidInduction
public import CatLib.FusionCategory.Frobenius.SmallOrdered
public import Mathlib.RepresentationTheory.Maschke

/-! # Pure braid splitting at small twist levels

The ordered group on one extra strand acts on the endomorphisms of
each word block. Its finiteness suffices for semisimplicity in that
degree. This applies simultaneously in all degrees at levels one and two.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Disk.Slots
open CategoryTheory FusionCenter ArtinBraid Sphere ColoredBraid Constituent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Disk.Slots
variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M)
local notation "N" => ribbonTwistLevel r

theorem pure_of_finite_ordered (n : ℕ) [Finite (Ordered N (n+1))] (X S : M) :
    Representation.IsSemisimpleRepresentation
      ((multiplicities X S n).comp (endpointPerm n).ker.subtype) := by
  apply pure_of_step
  intro w
  apply pureStep_semisimple M r w
  rw [Cuts.root_eq, ← ordered_range]
  let f := orderedMap N w
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  apply fixedLift_of_semisimple
  infer_instance

theorem pure_small_level (le : N ≤ 2) : PureSplitting M := by
  intro X S _ n
  let := finite_ordered N (n+1) (ribbonTwistLevel_pos r) le
  exact pure_of_finite_ordered M r n X S

end Disk.Slots

namespace External

def HigherLevelThreeBraids : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M), r.IsModular ℂ → 3 ≤ ribbonTwistLevel r → ThreeSplitting M

theorem modularThreeBraids_iff : ModularThreeBraids ↔ HigherLevelThreeBraids := by
  refine ⟨fun h M _ _ _ r hr _ => h M r hr,?_⟩
  intro h M _ _ r hr
  let := SimpleClass.fintype ℂ M
  rcases le_or_gt 3 (ribbonTwistLevel r) with hi|lo
  · exact h M r hr hi
  · exact fun X S _ => pure_small_level M r (by omega) X S 3

end External
end CatLib.Frobenius

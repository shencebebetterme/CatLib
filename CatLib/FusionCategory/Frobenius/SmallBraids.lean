/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:59:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnitarySplitting
public import CatLib.FusionCategory.Frobenius.CrossingPeriod
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.RepresentationTheory.Maschke

/-! # Reducing the pure braid input to modular categories on at least three strands

At most one Artin generator occurs on zero, one or two strands.
The ribbon twist bounds its order even on a nonsimple object.
Maschke's theorem therefore applies to the image of the braid action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory ArtinBraid FusionCenter ColoredBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

namespace Disk.Slots
variable {M : Type 1} [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M)

include r in
theorem finite_action_small (X : M) (n : ℕ) (hn : n ≤ 2) :
    Finite (action X (𝟙_ M) n).range := by
  let a := action X (𝟙_ M) n
  have gen : ∃ u, IsOfFinOrder u ∧ ∀ i, a (ArtinBraid.generator n i) = u := by
    by_cases h : 2 ≤ n
    · let i : Fin (n-1) := ⟨0,by omega⟩
      refine ⟨a (ArtinBraid.generator n i),?_,fun j => by rw [show j = i by omega]⟩
      refine isOfFinOrder_iff_pow_eq_one.mpr
        ⟨2 * ribbonTwistLevel r,Nat.mul_pos (by decide) (ribbonTwistLevel_pos r),?_⟩
      unfold a
      rw [pow_mul,action_generator]
      exact crossing_period r _ _ _ _ (by omega)
    · exact ⟨1,IsOfFinOrder.one,fun i => by have := i.isLt; omega⟩
  obtain ⟨u,fin,h⟩ := gen
  have inc : a.range ≤ Subgroup.zpowers u := by
    rintro _ ⟨g,rfl⟩
    have top : (⊤ : Subgroup (GroupOn n)) ≤ (Subgroup.zpowers u).comap a := by
      rw [← PresentedGroup.closure_range_of,Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      change a (ArtinBraid.generator n i) ∈ Subgroup.zpowers u
      rw [h]
      exact Subgroup.mem_zpowers _
    exact top (Subgroup.mem_top g)
  let : Finite (Subgroup.zpowers u) := fin.finite_zpowers
  exact Finite.of_injective (Subgroup.inclusion inc) (Subgroup.inclusion_injective inc)

include r in
theorem braid_small (X S : M) (n : ℕ) (hn : n ≤ 2) :
    (multiplicities X S n).IsSemisimpleRepresentation := by
  let a := action X (𝟙_ M) n
  let : Finite a.range := finite_action_small r X n hn
  let σ : Representation ℂ a.range (S ⟶ BraidPadding.word X n) := {
    toFun := fun g => Linear.rightComp ℂ S g.val.asIso.hom
    map_one' := LinearMap.ext fun f => Category.comp_id f
    map_mul' := fun _ _ => LinearMap.ext fun f => (Category.assoc f _ _).symm }
  apply (RepresentationTheory.semisimple_iff_of_span_eq (multiplicities X S n) σ ?_).mpr
  · infer_instance
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨a g,g,rfl⟩,rfl⟩
  · rintro ⟨⟨_,g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩

end Disk.Slots

namespace External
open Disk.Slots

def ModularPureBraids : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    (r : RibbonStructure M), r.IsModular ℂ → ∀ (X S : M) [Simple S] (n : ℕ), 3 ≤ n →
      Representation.IsSemisimpleRepresentation
        ((multiplicities X S n).comp (endpointPerm n).ker.subtype)

theorem PureBraids.modular (h : PureBraids) : ModularPureBraids := by
  intro M _ _ _ _ X S _ n _
  exact h M X S n

theorem ModularPureBraids.splitting (h : ModularPureBraids)
    (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    (r : RibbonStructure M) (hr : r.IsModular ℂ) : PureSplitting M := by
  let := SimpleClass.fintype ℂ M
  intro X S _ n
  rcases le_or_gt 3 n with hn|hn
  · exact h M r hr X S n hn
  · exact Boundary.normal_restriction _ _ (braid_small r X S n (by omega))

end External

namespace Palcoux
open Sphere External

theorem proposition41_of_pentagons (eg : ConfigurationIntegrality) (h : ModularPureBraids)
    (sec : ∀ r, 0 < r → FiveChamber r) (inj : OrderedBoundary) : Proposition41 := by
  apply highPure_iff.mp
  intro M _ _ _ _ r hr
  let : BraidedFusionCategory ℂ M := @BraidedFusionCategory.ofExisting ℂ _ M _ _ _
  obtain ⟨van,ss⟩ := high_of_pentagon M r hr
    (Disk.Slots.braid_iff_pure.mpr (h.splitting M r hr)) (sec _ (ribbonTwistLevel_pos r)) inj
  exact high_characters M r eg van ss

theorem proposition41_of_modular_configuration (eg : ConfigurationIntegrality) (h : ModularPureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) : Proposition41 :=
  proposition41_of_pentagons eg h (fun r hr => (sec r hr).five_chamber) inj

theorem proposition41_of_modular_pure (eg : EsnaultGroechenig) (h : ModularPureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) : Proposition41 :=
  proposition41_of_modular_configuration (configuration eg) h sec inj

end Palcoux
end CatLib.Frobenius

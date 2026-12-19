/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:25:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ModularCharacterCenter
public import CatLib.FusionCategory.Braid.PositiveLink
public import CatLib.Modular.HopfSeparation
public import CatLib.FusionRing.CharacterCompleteness

/-! # Testing generation by simple centralizers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
set_option maxHeartbeats 720000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "F" => (fun i : L => fusionFPDim ℂ (SimpleClass.rep i))
set_option backward.isDefEq.respectTransparency false
theorem kernel_iff_centralizes (pos : PositiveRibbon r) (i j : L) :
    hopfLinkCharacter r i (GrothendieckRing.of j.rep) = (F j:ℂ) ↔ Centralizes i.rep j.rep := by
  rw [hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,
    div_eq_iff (ribbonSimpleDimension_ne_zero r i),pos i,mul_comm]
  refine ⟨pos.centralizes_of_link i j,fun h => ?_⟩
  rw [← pos i,← pos j]
  exact r.sMatrix_of_centralizes ℂ i j h

theorem character_unit (pos : PositiveRibbon r) (j : L) :
    hopfLinkCharacter r u (GrothendieckRing.of j.rep) = (F j:ℂ) := by
  rw [kernel_iff_centralizes r pos]
  have e : Centralizes j.rep (𝟙_ C) := by
    change (β_ _ _).hom ≫ (β_ _ _).hom = _
    simp [braiding_tensorUnit_left,braiding_tensorUnit_right]
  exact (e.of_mono_right (fusionUnitClassRepIso (C := C) ℂ).hom).symm

include hm

/-- Equation (6.2). -/
theorem all_characters_modular : Function.Bijective (hopfLinkCharacter r) := by
  have inj := hopfLinkCharacter_injective_of_isModular r hm
  exact ⟨inj,characters_exhaustive (simpleBasis ℂ) _ inj rfl⟩

/-- A simple label generates iff the only simple class centralizing it
is the unit. No restrictions on multiplicities of constituents. -/
theorem generator_iff_unit_centralizer (pos : PositiveRibbon r) (j : L) :
    IsTensorGenerator j.rep ↔ ∀ i : L, Centralizes i.rep j.rep → i = u := by
  let E := grothendieckFusionEquiv (C := C) ℂ
  let B := fusionBasedRingData (C := C) ℂ
  let D := Complex.ofRealHom.comp (B.fpDimRingHom (fusionBasedRingData_isFusion ℂ).2
    (B.isTransitive_of_unital (fusionBasedRingData_isFusion ℂ).2))
  have val (i : L) : D (fusionObjectClass ℂ i.rep) = (F i:ℂ) := by
    exact congrArg Complex.ofReal (fusionFPDim_eq_basedRing ℂ i.rep).symm
  have unit : D.comp E.toRingHom = hopfLinkCharacter r u := by
    suffices (D.comp E.toRingHom).toIntLinearMap = (hopfLinkCharacter r u).toIntLinearMap from
      RingHom.ext fun a => LinearMap.congr_fun this a
    apply (simpleBasis ℂ).ext
    intro i
    rw [simpleBasis_apply]
    change D (grothendieckFusionEquiv ℂ _) = hopfLinkCharacter r u _
    rw [grothendieckFusionEquiv_of,val,character_unit r pos]
  rw [← trivialKernel_iff_tensorGenerator ℂ (fusionClassBasis_comm ℂ)]
  constructor
  · intro h i hi
    let χ := (hopfLinkCharacter r i).comp E.symm.toRingHom
    have eq : χ = D := by
      apply RingHom.ext
      apply h χ
      change hopfLinkCharacter r i (E.symm (fusionObjectClass ℂ j.rep)) = D (fusionObjectClass ℂ j.rep)
      rw [val,← grothendieckFusionEquiv_of]
      rw [show E.symm (grothendieckFusionEquiv ℂ (GrothendieckRing.of j.rep)) = _ from
        E.symm_apply_apply _,kernel_iff_centralizes r pos]
      exact hi
    apply (all_characters_modular r hm).1
    rw [← unit,← eq]
    exact RingHom.ext fun a => congrArg (hopfLinkCharacter r i) (E.symm_apply_apply a).symm
  intro h χ eq
  obtain ⟨i,hi⟩ := (all_characters_modular r hm).2 (χ.comp E.toRingHom)
  have cen : Centralizes i.rep j.rep := by
    rw [← kernel_iff_centralizes r pos,hi,← val]
    change χ (grothendieckFusionEquiv ℂ _) = _
    rw [grothendieckFusionEquiv_of]
    exact eq
  rw [h i cen,← unit] at hi
  intro a
  obtain ⟨b,rfl⟩ := E.surjective a
  exact DFunLike.congr_fun hi.symm b
end CatLib.FusionCenter

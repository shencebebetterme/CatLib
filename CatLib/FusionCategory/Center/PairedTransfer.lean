/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:40:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferLines
public import CatLib.FusionCategory.Center.BraidedPairS
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties

/-!
# Restriction of a paired transfer character

A pair consists of a positive lift and a negative lift. The reverse lift
centralizes the image of the positive section, so its dimension cancels
out of the normalized Hopf link on that section.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 680000

section Factor
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "d" => pivotalDimension ℂ r.toPivotal

theorem hopfLinkCharacter_rec (a b : SimpleClass C) :
    hopfLinkCharacter r a (of b.rep) * d a.rep = r.sMatrix ℂ a b := by
  have nz := ribbonDimension_ne_zero r a
  rw [hopfLinkCharacter_simple, ← ribbonTrace_id_eq_pivotalDimension]
  exact div_mul_cancel₀ _ nz

theorem hopfLinkCharacter_of_centralizes (a b : SimpleClass C) (h : Centralizes a.rep b.rep) :
    hopfLinkCharacter r a (of b.rep) = d b.rep := by
  have nz := ribbonDimension_ne_zero r a
  rw [ribbonTrace_id_eq_pivotalDimension] at nz
  apply mul_right_cancel₀ nz
  rw [hopfLinkCharacter_rec, r.sMatrix_of_centralizes ℂ a b h, mul_comm]

/-- A factor which centralizes the column has no effect on that normalized column. -/
theorem hopfLinkCharacter_factor (a b c z : SimpleClass C)
    (e : a.rep ≅ b.rep ⊗ c.rep) (h : Centralizes z.rep c.rep) :
    hopfLinkCharacter r a (of z.rep) = hopfLinkCharacter r b (of z.rep) := by
  have nz := ribbonDimension_ne_zero r a
  rw [ribbonTrace_id_eq_pivotalDimension] at nz
  apply mul_right_cancel₀ nz
  have dim : d a.rep = d b.rep * d c.rep := by
    rw [← pivotalDimension_tensor]
    exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
      (pivotalDimension_iso r.toPivotal e)
  rw [hopfLinkCharacter_rec,sMatrix_swap,← hopfLinkCharacter_rec,
    of_iso e,of_tensor,map_mul,hopfLinkCharacter_of_centralizes r z c h,dim,
    ← mul_assoc,hopfLinkCharacter_rec,sMatrix_swap r b,← hopfLinkCharacter_rec]
  ring

end Factor

section Section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    {p : PivotalStructure C} (hs : p.IsSpherical)
    {b : SimpleClass (Center C)} {χ : GrothendieckRing C →+* ℂ}
    (l : InducedUnit.Line p b χ)
local notation "R" => ribbonCenterOfSpherical ℂ p hs

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem simple_section (X : C) [Simple X] : Simple (Center.ofBraidedObj X) := by
  let : Simple ((Center.forget C).obj (Center.ofBraidedObj X)) := inferInstanceAs (Simple X)
  exact (Center.forget C).simple_of_simple_obj _

/-- The central label of a simple via the positive braided section. -/
def sectionLabel (X : C) [Simple X] : SimpleClass (Center C) :=
  @SimpleClass.of _ _ _ _ (simple_section X)

def sectionLabelIso (X : C) [Simple X] : (sectionLabel X).rep ≅ Center.ofBraidedObj X :=
  let := simple_section X
  SimpleClass.repOfIso _

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem centralizes_sections (X Y : C) :
    Centralizes (Center.ofBraidedObj X) (reverseBraided.obj Y) := by
  apply Center.ext
  change (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 _
  exact Iso.hom_inv_id _

include l hs in
/-- A central summand represented by a paired lift acts through its first component. -/
theorem paired_row {X Y : C} [Simple X] [Simple Y] (e : b.rep ≅ braidedPairLift X Y)
    (Z : C) [Simple Z] :
    χ (of Z) = hopfLinkCharacter (R) (sectionLabel X) (of (sectionLabel Z).rep) := by
  let c := @sectionLabel C _ _ (reverseBraiding C) Y _
  let f : c.rep ≅ reverseBraided.obj Y := @sectionLabelIso C _ _ (reverseBraiding C) Y _
  have h := ((centralizes_sections Z Y).of_iso_left (sectionLabelIso Z).symm).of_iso_right f.symm
  have g : b.rep ≅ (sectionLabel X).rep ⊗ c.rep :=
    e ≪≫ ((sectionLabelIso X).symm ⊗ᵢ f.symm)
  rw [← hopfLinkCharacter_factor (R) b _ c _ g h,
    ← l.row (R) (centerBraidingTwist_induced p),RingHom.comp_apply,
    ModularDimension.forgetRingHom_of]
  exact congrArg χ (of_iso ((Center.forget C).mapIso (sectionLabelIso Z))).symm

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem section_dimension (X : C) [Simple X] :
    pivotalDimension ℂ (R).toPivotal (sectionLabel X).rep = pivotalDimension ℂ p X := by
  rw [← ribbonTrace_id_eq_pivotalDimension,
    centerDimension_eq_pivotalDimension p (R) (centerBraidingTwist_induced p)]
  exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
    (pivotalDimension_iso p ((Center.forget C).mapIso (sectionLabelIso X)))

include l hs in
theorem paired_link {X Y : C} [Simple X] [Simple Y] (e : b.rep ≅ braidedPairLift X Y)
    (Z : C) [Simple Z] :
    χ (of Z) * pivotalDimension ℂ p X = (R).sMatrix ℂ (sectionLabel X) (sectionLabel Z) := by
  rw [paired_row hs l e, ← section_dimension hs X,hopfLinkCharacter_rec]

include l hs in
theorem paired_of_centralizes {X Y : C} [Simple X] [Simple Y] (e : b.rep ≅ braidedPairLift X Y)
    (Z : C) [Simple Z] (h : Centralizes X Z) :
    χ (of Z) = pivotalDimension ℂ p Z := by
  have t : Centralizes (Center.ofBraidedObj X) (Center.ofBraidedObj Z) := by
    apply Center.ext
    exact h
  have w := (t.of_iso_left (sectionLabelIso X).symm).of_iso_right (sectionLabelIso Z).symm
  rw [paired_row hs l e,hopfLinkCharacter_of_centralizes _ _ _ w,section_dimension]

end Section
end CatLib.FusionCenter

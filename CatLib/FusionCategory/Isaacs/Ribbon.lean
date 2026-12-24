/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:34:15 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.Criterion

/-! # Isaacs integrality for ribbon categories

Etingof, Nikshych and Ostrik, Proposition 5.2. The proof only uses
a spherical pivot and a central lift for the particular simple being
tested. In a braided category every simple has such a lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open CategoryTheory MonoidalCategory FusionCenter InducedUnit GrothendieckRing
open scoped Classical ComplexOrder
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "K" => GrothendieckRing C
local notation "I" => SimpleClass C

open ModularDimension
attribute [local instance] BraidedFusionCategory.ofExisting

/-- Symmetry of the central Hopf-link matrix identifies the Isaacs
value with the opposite normalized row of the center. -/
theorem value_central [Fintype (SimpleClass (Center C))] (χ : K →+* ℂ)
    (j : SimpleClass (Center C)) :
    value p hs 0 χ j.rep.1 =
      hopfLinkCharacter (ribbonCenterOfSpherical ℂ p hs) j (of (centralObject p hs χ)) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have t := DFunLike.congr_fun ((line p hs χ).row r ht) (of j.rep)
  rw [RingHom.comp_apply,forgetRingHom_of,hopfLinkCharacter_simple,
    centerDimension_eq_pivotalDimension p r ht] at t
  rw [value_zero,t,centralObject,hopfLinkCharacter_simple,
    centerDimension_eq_pivotalDimension p r ht,r.sMatrix_comm ℂ (centralClass p hs χ) j]
  have h := (classDim_pos p hs χ).ne'
  change classDim p hs χ * (_ / classDim p hs χ) / _ = _
  rw [mul_div_cancel₀ _ h]

theorem value_lift_integral (χ : K →+* ℂ) (Z : Center C) [Simple Z] :
    IsIntegral ℤ (value p hs 0 χ Z.1) := by
  let := SimpleClass.fintype ℂ (Center C)
  have e : (SimpleClass.of Z).rep.1 ≅ Z.1 := (Center.forget C).mapIso (SimpleClass.repOfIso Z)
  rw [← value_iso p hs 0 χ e,value_central]
  exact grothendieck_character_isIntegral _ _

theorem braided_isaacs [BraidedCategory C] : IsIsaacsAt p hs 0 := by
  intro χ X hX
  let Z := Center.ofBraidedObj X
  let : Simple ((Center.forget C).obj Z) := hX
  let : Simple Z := (Center.forget C).simple_of_simple_obj _
  exact value_lift_integral p hs χ Z

theorem ribbon_isaacs [BraidedCategory C] (r : RibbonStructure C) :
    IsIsaacsAt r.toBraidingTwist.toPivotal r.isSpherical 0 :=
  braided_isaacs _ _

end CatLib.SphericalCharacter

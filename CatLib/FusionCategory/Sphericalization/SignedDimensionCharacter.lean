/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:26:27 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign
public import CatLib.FusionCategory.Sphericalization.SignedGaloisField
public import CatLib.FusionCategory.Sphericalization.LiftFieldMembership

/-! # The dimension character of the signed quotient

The chosen pivotal structure belongs to the spherical cover. Its value
on the central sign is minus one, so it induces an integral-ring
character on the negative quotient, without requiring a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "q" => quotientMap (signClass C + 1)
local notation "P" => coverPivotal C

variable {C} in
theorem simpleDimension_ne (i : SimpleClass C) : simpleDimension C i ≠ 0 := by
  obtain ⟨r,hr,h⟩ := positive_rep i
  unfold simpleDimension
  rw [h]
  exact Complex.ofReal_ne_zero.mpr hr.ne'

/-- A character in the negative sector factors through the signed quotient. -/
def signedCharacterOf (χ : GrothendieckRing (D) →+* ℂ) (h : χ (signClass C) = -1) :
    signedGrothendieckRing C →+* ℂ :=
  (quotientLift (signClass C + 1) χ.toIntAlgHom (by
    change χ _ = 0
    rw [map_add,map_one,h,neg_add_cancel])).toRingHom

theorem signedCharacterOf_pullback (χ : GrothendieckRing (D) →+* ℂ) (h : χ (signClass C) = -1) :
    (signedCharacterOf C χ h).comp q = χ := RingHom.ext fun _ => rfl

variable [Fintype (SimpleClass (Cover C))]

def signedDimensionCharacter : signedGrothendieckRing C →+* ℂ :=
  signedCharacterOf C (pivotalCharacter (P)) (by
    rw [signClass,pivotalCharacter_of]
    exact signObject_dimension C)

theorem signedDimensionCharacter_pullback :
    (signedDimensionCharacter C).comp q = pivotalCharacter (P) :=
  signedCharacterOf_pullback C _ _

theorem signedDimensionCharacter_apply (i : SimpleClass C) :
    signedDimensionCharacter C (signedGrothendieckBasis C i) = simpleDimension C i := by
  rw [signedGrothendieckBasis_apply,← RingHom.comp_apply,signedDimensionCharacter_pullback,
    pivotalCharacter_of]
  exact coverPivotal_dimension C _

theorem signedDimensionCharacter_codegree
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    signedQuotientCodegree C (signedDimensionCharacter C) = categoricalDimOfIso ℂ s := by
  rw [signedQuotientCodegree,intrinsicDimension_eq_sum C s]
  simp only [signedDimensionCharacter_apply,simpleDimension_dual,sq]

end CatLib.IntrinsicSphericalization

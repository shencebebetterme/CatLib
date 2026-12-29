/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:58 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SignedWeight
public import CatLib.FusionCategory.Center.NegativeIndicator
public import CatLib.FusionCategory.Center.PerronOrbit

/-! # Passing from the spherical cover to the signed quotient

The cover has the same dimension field. Its pivotal reciprocal is
half the signed reciprocal and its indicator weight is unchanged.
Here we use the spherical cover with the canonical choice of lifts.
See Palcoux, *Grothendieck rings of rank 5*, §§3.1 and 5.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution CongruenceProjection IntermediateField
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "H" => (R →+* ℂ)
local notation "Q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "hs" => coverPivotal_spherical C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "e" => signedDimensionCharacter C
local notation "E" => f (e)

/-- Changing the lift negates the second indicator. -/
theorem secondIndicator_opposite (i : I) :
    secondIndicator (P) (simpleClasses C (true, i)).rep = -(signedIndicatorCoefficient C i:ℂ) := by
  let := Fintype.ofEquiv _ (simpleClasses C)
  let Z := negativeCentralInvolution C
  let t := (Center.forget (D)).mapIso Z.square
  let j := positiveClass C i
  have eq : (simpleClasses C (true, i)).rep ≅
      (tensorSimplePerm Z.obj.1 t j).rep :=
    signedObjectIso C true i ≪≫ (signLeft C (positive C i)).symm ≪≫
      whiskerLeftIso (signObject C) (positiveRepIso C i).symm ≪≫ (tensorSimplePermRep Z.obj.1 t j).symm
  rw [secondIndicator_iso (P) eq, signedIndicatorCoefficient_val]
  exact Z.sign_indicator (hs) j

variable [Fintype (SimpleClass (Cover C))]

theorem dimensionField_cover : dimensionField (D) = K := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have h := coverDimension_mem_dimensionField (C:=C) i.rep
    rcases pivotal_eq_signed (P) (hs) i with pos | neg
    · rwa [pos] at h
    · rw [neg] at h
      have e' := (K).neg_mem h
      rwa [neg_neg] at e'
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have d : pivotalDimension ℂ (P) (positive C i) = simpleDimension C i :=
      coverPivotal_dimension C _
    rw [← d]
    exact spherical_mem_dimensionField (P) (hs) _

theorem cover_spherical_global :
    ∑ i : SimpleClass (D), pivotalDimension ℂ (P) i.rep ^ 2 = 2 * E := by
  have h := signedQuotientCodegree_pullback C (e)
  rw [signedDimensionCharacter_pullback] at h
  exact (dualCodegree_conjugate_pivotal (P) (hs) (RingEquiv.refl ℂ)).symm.trans h

theorem cover_reciprocal :
    (pivotalReciprocal (P) (hs):ℂ) = (signedReciprocal C:ℂ) / 2 := by
  simp only [pivotalReciprocal, cover_spherical_global, signedReciprocal_val,
    mul_inv_rev, div_eq_mul_inv]

theorem signedIndicatorClass_pullback (χ : H) :
    ∑ i : SimpleClass (D), secondIndicator (P) i.rep * χ (Q (GrothendieckRing.of i.rep)) =
      2 * χ (signedIndicatorClass C) := by
  rw [← (simpleClasses C).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    signedIndicatorClass_eval, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [secondIndicator_opposite, signedIndicatorCoefficient_val,
    GrothendieckRing.of_iso (signedObjectIso C true i),
    GrothendieckRing.of_iso (signedObjectIso C false i)]
  simp only [signedObject, ite_true, Bool.false_eq_true, ite_false, signedQuotient_opposite,
    map_neg, neg_mul_neg, signedGrothendieckBasis_apply, two_mul]

theorem cover_indicator :
    (pivotalIndicator (P) (hs):ℂ) = (signedIndicatorWeight C:ℂ) := by
  have h := signedIndicatorClass_pullback C (e)
  change ∑ i : SimpleClass (D), secondIndicator (P) i.rep *
    ((e).comp Q) (GrothendieckRing.of i.rep) = _ at h
  simp only [signedDimensionCharacter_pullback, pivotalCharacter_of] at h
  simp only [pivotalIndicator, cover_spherical_global, h, signedIndicatorWeight_val]
  exact mul_div_mul_left _ _ two_ne_zero

end CatLib.IntrinsicSphericalization

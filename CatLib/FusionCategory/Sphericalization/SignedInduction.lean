/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:31:28 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedUnitColumn
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Sphericalization.IntrinsicGaloisComparison
public import CatLib.FusionCategory.Center.SphericalCharacter
public import CatLib.FusionCategory.Center.LineCodegree
public import CatLib.FusionCategory.Frobenius.FPCodegree

/-! # Induced-unit constituents in the signed Grothendieck order

The restriction of each one-dimensional constituent has signed unit
coefficient one. Reciprocity computes the signed evaluations of the
Perron constituent. This implements the comparison in S. Palcoux,
*Grothendieck rings of rank 5*, §3.1, pp. 4–5, in arbitrary rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

attribute [local instance] fusionCategory_center FusionCategory.center
open FusionCenter.Restriction SphericalCharacter
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "A" => centralClass (P) (S)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

/-- The restriction of an induced-unit constituent, projected to the signed order. -/
def signedInduction (χ : GrothendieckRing (D) →+* ℂ) : R :=
  q (GrothendieckRing.of ((A) χ).rep.1)

theorem signedInduction_unit (χ : GrothendieckRing (D) →+* ℂ) :
    (B).repr (signedInduction C χ) u = 1 := by
  let := SimpleClass.fintype ℂ (Center (D))
  let Z := (A) χ
  have pos := (positiveUnit_restrictionCoeff C Z).trans
    ((vacuum_induction Z).trans (line (P) (S) χ).one)
  have neg := unit_sign_restriction_disjoint C Z
  dsimp only at neg
  rw [pos,mul_one] at neg
  rw [signedInduction,signed_repr_obj]
  change (restrictionCoeff ℂ (Center.forget (D)) (simpleClasses C (false,u)) Z : ℤ) -
    restrictionCoeff ℂ (Center.forget (D)) (simpleClasses C (true,u)) Z = 1
  rw [pos,neg]
  norm_num

theorem signedInduction_dimension (χ : GrothendieckRing (D) →+* ℂ) :
    e (signedInduction C χ) = 2 * f (e) / dualCodegree χ := by
  rw [signedInduction,← RingHom.comp_apply,signedDimensionCharacter_pullback,pivotalCharacter_of]
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [((line (P) (S) χ).dimension_and_transfer (S)).1,
    globalPivotalDimension_twice C (P) (coverPivotal_dimension C) s,
    signedDimensionCharacter_codegree C s]

theorem signedInduction_ratio (χ : K) :
    pivotalDimension ℂ (P) ((A) (χ.comp q)).rep.1 = f (e) / f χ := by
  have h := signedInduction_dimension C (χ.comp q)
  rw [signedInduction,← RingHom.comp_apply,signedDimensionCharacter_pullback,pivotalCharacter_of,
    signedQuotientCodegree_pullback,mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)] at h
  exact h

theorem cover_fp_codegree : dualCodegree (d) = 2 * ((F) : ℂ) := by
  rw [Frobenius.Tower.OrbitDegree.fp_codegree,globalFPDim_twice C,
    Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem signedInduction_perron (χ : K) :
    χ (signedInduction C (d)) / f χ =
      (fusionFPDim ℂ ((A) (χ.comp q)).rep.1 : ℂ) / (F) := by
  have h := (line (P) (S) (χ.comp q)).reciprocity (S) (line (P) (S) (d))
  rw [cover_fp_codegree,signedQuotientCodegree_pullback,RingHom.comp_apply,RingHom.comp_apply,
    fusionFPCharacter_of,Complex.ofRealHom_eq_coe] at h
  apply (div_eq_div_iff (signedQuotientCodegree_ne C χ)
    (Complex.ofReal_ne_zero.mpr (fusionGlobalFPDim_pos (C := C)).ne')).mpr
  unfold signedInduction
  linear_combination h / 2

theorem signedInduction_vacuum :
    e (signedInduction C (d)) / f (e) = ((F) : ℂ)⁻¹ := by
  rw [signedInduction_dimension,cover_fp_codegree,mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  field_simp [signedQuotientCodegree_ne C (e)]

end CatLib.IntrinsicSphericalization

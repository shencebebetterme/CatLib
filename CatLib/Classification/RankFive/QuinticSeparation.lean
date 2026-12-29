/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:46:33 +08:00
-/
module

public import CatLib.Classification.RankFive.SignedProfile
public import CatLib.Classification.RankFive.DyadicUnits

/-! # The signed quintic rows are distinct above two

Each reciprocal weight is a conjugate of the pivotal one. The integral
Galois units then express every signed codegree as a sum of five unit
evaluations. The argument only needs the signed character orbit and
applies to an arbitrary complex fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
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
open FusionCenter.Restriction SphericalCharacter GrothendieckRing
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "A" => centralClass (P) (S)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)
local notation "E" => f (e)

namespace SignedProfileData
variable {γ : G} (p : SignedProfileData C γ)
    (l : Fin 5 ≃ (signedGrothendieckRing C →+* ℂ)) (r : Fin 5 ≃ SimpleClass C)
    (deg : Module.finrank ℚ (dimensionField C) = 5)
    (r0 : r 0 = fusionUnitClass ℂ)

local notation "U" => (Matrix.of (fun (i j : Fin 5) => l i ((B) (r j))))
local notation "W" => (fun j k t => signedCoefficient C (r j) (r k) (r t))


include p deg in
theorem orbit_row (i : Fin 5) : ∃ σ : G, σ.toRingHom.comp (e) = l i :=
  p.profile.in_orbit.mp (p.profile.orbit_full l deg _)

include p deg in
theorem orbit_to (i k : Fin 5) : ∃ σ : G, σ.toRingHom.comp (l i) = l k := by
  obtain ⟨α,hα⟩ := p.orbit_row l deg i
  obtain ⟨β,hβ⟩ := p.orbit_row l deg k
  refine ⟨β * α⁻¹,?_⟩
  rw [← hα,← hβ]
  apply RingHom.ext
  intro z
  change β (α⁻¹ (α ((e) z))) = β ((e) z)
  simp

include p deg in
theorem signed_orbit_dual (i : Fin 5) (j : I) :
    l i ((B) (fusionDualClass ℂ j)) = l i ((B) j) := by
  obtain ⟨σ,hσ⟩ := p.orbit_row l deg i
  rw [← hσ,RingHom.comp_apply,RingHom.comp_apply,signedDimensionCharacter_apply,
    signedDimensionCharacter_apply,simpleDimension_dual]

include p deg in
theorem signed_orbit_square (i : Fin 5) : f (l i) = ∑ j, (U) i j ^ 2 := by
  rw [signedQuotientCodegree,← r.sum_comp]
  simp only [Matrix.of_apply,p.signed_orbit_dual l deg,sq]

include p deg r0 in
theorem signed_orbit_table : IntegralCharacterTable (dimensionField C) (U) (W) where
  mem i j := by
    obtain ⟨σ,hσ⟩ := p.orbit_row l deg i
    rw [Matrix.of_apply,← hσ,RingHom.comp_apply,signedDimensionCharacter_apply]
    exact aut_mem_of_normal (dimensionField C)
      (IntermediateField.subset_adjoin ℚ (Set.range (simpleDimension C)) ⟨r j,rfl⟩) σ
  integral i j := signed_character_integral C _ _
  one i := by rw [Matrix.of_apply,r0,signed_basis_unit,map_one]
  orth i k ne := by
    have t := signed_cross_character C (l i) (l k) (l.injective.ne ne)
    rw [← r.sum_comp] at t
    simp only [p.signed_orbit_dual l deg] at t
    exact t
  mul i j k := by
    obtain ⟨σ,hσ⟩ := p.orbit_row l deg i
    simp only [Matrix.of_apply,← hσ,RingHom.comp_apply,signedDimensionCharacter_apply]
    rw [← map_mul,simpleDimension_product_numbered,map_sum]
    simp only [map_mul,map_intCast,signedTensor]

omit [Fintype (SimpleClass (Cover C))] [Fintype (signedGrothendieckRing C →+* ℂ)] in
private theorem coefficients (χ : K) (z : R) :
    (∑ j, (((B).repr z (r j) : ℤ) : ℂ) * χ ((B) (r j))) = χ z := by
  conv_rhs => rw [← (B).sum_repr z,map_sum,← r.sum_comp]
  simp only [zsmul_eq_mul,map_mul,map_intCast]

include p deg r0 in
theorem signed_orbit_separated :
    (p.signed_orbit_table l r deg r0).Separated := by
  apply IntegralCharacterTable.separated_of_unit_sum
  · intro σ
    refine ⟨p.profile.renumber l σ,p.profile.renumber_order l deg σ,fun i j => ?_⟩
    rw [Matrix.of_apply,Matrix.of_apply,MassProfile.renumber_apply]
    rfl
  intro i
  have rat (k) : ∃ w : Rˣ, l i w = f (l i) / f (l k) := by
    obtain ⟨σ,hσ⟩ := p.orbit_to l deg i k
    obtain ⟨w,hw⟩ := exists_conjugate_unit C σ
    exact ⟨w,by rw [hw,signedQuotientCodegree_conjugate,hσ]⟩
  choose v h using rat
  refine ⟨fun k j => (B).repr ↑(v k) (r j),fun k j => (B).repr ↑(v k)⁻¹ (r j),?_,?_⟩
  · intro k
    simp only [Matrix.of_apply,coefficients,← map_mul,Units.mul_inv,map_one]
  · rw [← p.signed_orbit_square l r deg]
    simp only [Matrix.of_apply,coefficients,h,div_eq_mul_inv,← Finset.mul_sum]
    rw [l.sum_comp (fun χ => (f χ)⁻¹),signed_inverse_sum C p.full,mul_one]

end SignedProfileData
end CatLib.RankFive

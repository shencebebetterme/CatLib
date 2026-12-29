/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:34:59 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedInduction
public import CatLib.FusionCategory.Sphericalization.SignedGaloisUnits
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.FusionCategory.Dimension.CharacterEquality
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.NumberTheory.ComplexStabilizer

/-! # Two distributions on the signed characters

The Perron column and a Galois conjugate of the pivotal column give
positive, equivariant weights. The quotient comes from the signed order,
so every other conjugate column gives an integral mixed moment. These
are the mass comparisons of S. Palcoux, *Grothendieck rings of rank 5*,
§§3.1 and 6.1. They hold without a rank or braiding assumption.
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


theorem signed_character_integral (χ : K) (z : R) : IsIntegral ℤ (χ z) := by
  let := Module.Finite.of_basis (signedGrothendieckBasis C)
  exact (IsIntegral.of_finite ℤ z).map χ.toIntAlgHom

/-- Galois acts on characters of every order by postcomposition. -/
def characterPerm (T : Type*) [Ring T] : G →* Equiv.Perm (T →+* ℂ) where
  toFun σ :=
    { toFun := fun χ => σ.toRingHom.comp χ
      invFun := fun χ => σ.symm.toRingHom.comp χ
      left_inv := by intro χ; ext z; exact σ.symm_apply_apply _
      right_inv := by intro χ; ext z; exact σ.apply_symm_apply _ }
  map_one' := by ext χ z; rfl
  map_mul' _ _ := by ext χ z; rfl

theorem characterPerm_apply {T : Type*} [Ring T] (σ : G) (χ : T →+* ℂ) :
    characterPerm T σ χ = σ.toRingHom.comp χ := rfl

attribute [local instance] fusionCategory_center FusionCategory.center
open FusionCenter.Restriction SphericalCharacter
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "A" => centralClass (P) (S)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C


attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)
local notation "V" => signedInduction C (d)

/-- Perron weights of the signed characters. -/
def inductionMass (χ : K) : ℝ := fusionFPDim ℂ ((A) (χ.comp q)).rep.1 / (F)

/-- The reciprocal codegree in a given complex embedding. -/
def conjugateMass (γ : G) (χ : K) : ℝ := (γ (f χ)).re⁻¹

theorem inductionMass_eq (χ : K) :
    (inductionMass C χ : ℂ) = χ (V) / f χ := by
  rw [inductionMass,Complex.ofReal_div,signedInduction_perron]

theorem inductionMass_unit : inductionMass C (e) = (F)⁻¹ := by
  apply Complex.ofReal_injective
  rw [inductionMass_eq,signedInduction_vacuum,Complex.ofReal_inv]

omit [Fintype (SimpleClass (Cover C))] in
theorem conjugateMass_eq (γ : G) (χ : K) :
    (conjugateMass C γ χ : ℂ) = (γ (f χ))⁻¹ := by
  rw [conjugateMass,Complex.ofReal_inv,signedQuotientCodegree_conjugate,
    (signedQuotientCodegree_pos C _).2]

omit [Fintype (SimpleClass (Cover C))] in
theorem conjugateMass_pos (γ : G) (χ : K) : 0 < conjugateMass C γ χ := by
  rw [conjugateMass,inv_pos,signedQuotientCodegree_conjugate]
  exact (signedQuotientCodegree_pos C _).1

theorem inductionMass_action (σ : G) (χ : K) :
    σ (inductionMass C χ : ℂ) = (inductionMass C (J σ χ) : ℂ) := by
  rw [inductionMass_eq,inductionMass_eq,map_div₀,signedQuotientCodegree_conjugate]
  rfl

omit [Fintype (SimpleClass (Cover C))] in
theorem conjugateMass_action (γ σ : G) (χ : K) :
    σ (conjugateMass C γ χ : ℂ) = (conjugateMass C γ (J σ χ) : ℂ) := by
  rw [conjugateMass_eq,conjugateMass_eq,map_inv₀,
    aut_comm_of_abelian (dimensionField C) (signedQuotientCodegree_mem C χ) σ γ,
    signedQuotientCodegree_conjugate C σ,characterPerm_apply]


omit [Fintype (SimpleClass (Cover C))] in
theorem conjugateMass_mem (γ : G) (χ : K) :
    (conjugateMass C γ χ : ℂ) ∈ dimensionField C := by
  rw [conjugateMass_eq]
  exact (dimensionField C).inv_mem (aut_mem_of_normal _ (signedQuotientCodegree_mem C χ) γ)

open TensorCategory.FrobeniusPerron

theorem signedInduction_lower (χ : K) :
    1 ≤ fusionFPDim ℂ ((A) (χ.comp q)).rep.1 := by
  let := AdmitsFusion.ofExisting ℂ (D)
  refine one_le_FPdim ℂ _ fun zero => ?_
  let := central_nontrivial (P) (S) (χ.comp q)
  obtain ⟨a,b,ne⟩ := exists_pair_ne (𝟙_ (D) ⟶ (centralObject (P) (S) (χ.comp q)).1)
  exact ne (zero.eq_of_tgt _ _)

theorem inductionMass_pos (χ : K) : 0 < inductionMass C χ :=
  div_pos (lt_of_lt_of_le one_pos (signedInduction_lower C χ)) fusionGlobalFPDim_pos

theorem inductionMass_mem
    (mem : ∀ i : I, (fusionFPDim ℂ i.rep : ℂ) ∈ dimensionField C) (χ : K) :
    (inductionMass C χ : ℂ) ∈ dimensionField C := by
  let W := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))
  rw [inductionMass,Complex.ofReal_div,← fusionFPDim_map ℂ W
    (fun _ _ => Iso.refl _) (Iso.refl _),fusionFPDim_sum_simples ℂ,Complex.ofReal_sum]
  refine (dimensionField C).div_mem ((dimensionField C).sum_mem fun i _ => ?_) ?_
  · rw [Complex.ofReal_mul,Complex.ofReal_natCast]
    exact (dimensionField C).mul_mem ((dimensionField C).natCast_mem _) (mem i)
  · rw [fusionGlobalFPDim,finsum_eq_sum_of_fintype,Complex.ofReal_sum]
    refine (dimensionField C).sum_mem fun i _ => ?_
    rw [Complex.ofReal_pow]
    exact (dimensionField C).pow_mem (mem i) 2

theorem inductionMass_eq_unit
    (χ : K) (h : inductionMass C χ ≤ inductionMass C (e)) :
    fusionFPDim ℂ ((A) (χ.comp q)).rep.1 = 1 := by
  refine le_antisymm ?_ (signedInduction_lower C χ)
  rw [inductionMass_unit,inductionMass,← one_div] at h
  exact (div_le_div_iff_of_pos_right fusionGlobalFPDim_pos).mp h

theorem inductionMass_ratio_min (γ : G) (χ : K) :
    inductionMass C (e) / conjugateMass C γ (e) ≤
      inductionMass C χ / conjugateMass C γ χ := by
  let T := ((A) (χ.comp q)).rep.1
  have bound := re_character_le_positive (γ.toRingHom.comp (pivotalCharacter (P)))
    (fusionFPCharacter ℂ) (fun i => by rw [fusionFPCharacter_of]; exact fusionFPDim_rep_pos ℂ i) T
  dsimp only [T] at bound
  rw [RingHom.comp_apply,pivotalCharacter_of,signedInduction_ratio,fusionFPCharacter_of] at bound
  have t : γ (f (e) / f χ) = ((conjugateMass C γ χ / conjugateMass C γ (e) : ℝ) : ℂ) := by
    rw [map_div₀,Complex.ofReal_div,conjugateMass_eq,conjugateMass_eq,inv_div_inv]
  change (γ (f (e) / f χ)).re ≤ fusionFPDim ℂ T at bound
  rw [t,Complex.ofReal_re] at bound
  rw [inductionMass_unit,inductionMass,div_le_div_iff₀ (conjugateMass_pos C γ _)
    (conjugateMass_pos C γ _),div_mul_eq_mul_div,
    inv_mul_eq_div]
  exact (div_le_div_iff_of_pos_right fusionGlobalFPDim_pos).mpr
    ((div_le_iff₀ (conjugateMass_pos C γ _)).mp bound)


theorem exists_conjugate_unit (γ : G) :
    ∃ w : Rˣ, ∀ χ : K, χ w = f χ / γ (f χ) := by
  let := SimpleClass.fintype ℂ (Center (D))
  obtain ⟨_,_,⟨w,hw⟩,h⟩ := exists_signedGaloisUnit_of_automorphism C γ.toRingEquiv
  exact ⟨w,fun χ => by rw [hw]; exact h χ⟩

theorem exists_induction_ratio (γ : G) :
    ∃ z : R, ∀ χ : K,
      χ z = (inductionMass C χ : ℂ) / conjugateMass C γ χ := by
  obtain ⟨w,hw⟩ := exists_conjugate_unit C γ
  refine ⟨V * ↑(w⁻¹),fun χ => ?_⟩
  apply mul_right_cancel₀ (w.isUnit.map χ).ne_zero
  rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hw,inductionMass_eq,conjugateMass_eq]
  field_simp [signedQuotientCodegree_ne C χ]

theorem induction_ratio_integral (γ : G) (χ : K) :
    IsIntegral ℤ ((inductionMass C χ : ℂ) / conjugateMass C γ χ) := by
  obtain ⟨z,h⟩ := exists_induction_ratio C γ
  rw [← h]
  exact signed_character_integral C χ z

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
    (full : Fintype.card (signedGrothendieckRing C →+* ℂ) = Fintype.card (SimpleClass C))
include full

theorem inductionMass_sum : ∑ χ : K, inductionMass C χ = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [inductionMass_eq]
  rw [signed_unit_column C full,signedInduction_unit]
  norm_num

omit [Fintype (SimpleClass (Cover C))] in
theorem conjugateMass_sum (γ : G) : ∑ χ : K, conjugateMass C γ χ = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [conjugateMass_eq,← map_inv₀,← map_sum,signed_inverse_sum C full,
    map_one,Complex.ofReal_one]

theorem exists_conjugate_coefficient (γ : G) (z : R) :
    ∃ n : ℤ, ∑ χ : K, (conjugateMass C γ χ : ℂ) * χ z = n := by
  obtain ⟨w,hw⟩ := exists_conjugate_unit C γ
  refine ⟨(B).repr (↑w * z) u,?_⟩
  rw [← signed_unit_column C full]
  apply Finset.sum_congr rfl
  intro χ _
  rw [map_mul,hw,conjugateMass_eq]
  field_simp [signedQuotientCodegree_ne C χ]

theorem induction_mixed_integer (γ σ : G) :
    ∃ n : ℤ, ∑ χ : K, conjugateMass C γ (J σ χ) *
      (inductionMass C χ / conjugateMass C γ χ) = (n : ℝ) := by
  obtain ⟨z,h⟩ := exists_induction_ratio C γ
  obtain ⟨n,r⟩ := exists_conjugate_coefficient C full (σ * γ) z
  refine ⟨n,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_sum,Complex.ofReal_intCast,← r]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_div,h,← conjugateMass_action,
    conjugateMass_eq,conjugateMass_eq,map_inv₀,AlgEquiv.mul_apply]

theorem induction_mixed_bound (γ σ : G) :
    1 ≤ ∑ χ : K, conjugateMass C γ (J σ χ) *
      (inductionMass C χ / conjugateMass C γ χ) := by
  obtain ⟨n,r⟩ := induction_mixed_integer C full γ σ
  have hn : 0 < (n : ℝ) := by
    rw [← r]
    let : Nonempty K := ⟨e⟩
    exact Finset.sum_pos (fun χ _ => mul_pos (conjugateMass_pos C γ _)
        (div_pos (inductionMass_pos C _) (conjugateMass_pos C γ _))) Finset.univ_nonempty
  rw [r]
  have b : 0 < n := by exact_mod_cast hn
  exact_mod_cast (show 1 ≤ n by omega)

end CatLib.IntrinsicSphericalization

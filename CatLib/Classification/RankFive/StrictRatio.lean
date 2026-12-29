/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:18:08 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CoverImage
public import CatLib.Classification.RankFive.SignedRank
public import CatLib.Classification.RankFive.PerfectGenerators

/-! # Strict minima of the signed mass ratios

Equality in the Perron comparison gives a subcategory of the cover.
If its image contains only the unit, use the signed unit coefficient.
Otherwise generation in perfect rank five gives the entire category.
This proves the separation step of S. Palcoux, *Grothendieck rings of
complex fusion categories, rank 5*, §6.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "Q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "S" => coverPivotal_spherical C
local notation "A" => centralClass (P) (S)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (SimpleClass (Cover C))]

private theorem signed_induction_of_support {χ : GrothendieckRing (D) →+* ℂ}
    (triv : ∀ i : I, i ≠ u → ∀ b : Bool,
      Module.finrank ℂ ((simpleClasses C (b,i)).rep ⟶ ((A) χ).rep.1) = 0) :
    signedInduction C χ = (B) u := by
  apply (B).ext_elem
  intro i
  rw [Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h : i = u
  · subst i
    rw [ite_eq_left rfl,signedInduction_unit]
  · rw [ite_eq_right (Ne.symm h),signedInduction,signed_repr_obj,triv i h false,triv i h true]
    simp

variable [Fintype (signedGrothendieckRing C →+* ℂ)] {γ : G}
namespace SignedDeficit
variable (p : SignedDeficit C γ)
include p

/-- Equality of the ratios at a nonunit character contradicts a deficit. -/
theorem strict_ratio (perfect : Subsingleton (Skeleton C)ˣ)
    (χ : K) (ne : χ ≠ e) : p.profile.a (e) < p.profile.a χ := by
  refine (p.profile.amin χ).lt_of_ne ?_
  intro eq
  let Z := ((A) (χ.comp Q)).rep.1
  have gt : 1 < fusionFPDim ℂ Z := by
    have h := p.strict χ ne
    rw [inductionMass_unit,inductionMass,← one_div] at h
    exact (div_lt_div_iff_of_pos_right fusionGlobalFPDim_pos).mp h
  have ratio : γ (f (e) / f χ) = (fusionFPDim ℂ Z : ℂ) := by
    have m : inductionMass C (e) / conjugateMass C γ (e) =
        inductionMass C χ / conjugateMass C γ χ := eq
    rw [inductionMass_unit,inductionMass] at m
    rw [map_div₀,← inv_div_inv,← conjugateMass_eq,← conjugateMass_eq,← Complex.ofReal_div]
    apply congrArg Complex.ofReal
    have hF : 0 < F := fusionGlobalFPDim_pos
    have hu := conjugateMass_pos C γ (e)
    have hc := conjugateMass_pos C γ χ
    change (F)⁻¹ / conjugateMass C γ (e) =
      fusionFPDim ℂ Z / (F) / conjugateMass C γ χ at m
    field_simp at m ⊢
    exact m
  let ξ := γ.toRingHom.comp (pivotalCharacter (P))
  let d : GrothendieckRing (D) →+* ℝ := fusionFPCharacter ℂ
  have pos (i : SimpleClass (D)) : 0 < d (GrothendieckRing.of i.rep) := by
    rw [show d = fusionFPCharacter ℂ from rfl,fusionFPCharacter_of]
    exact fusionFPDim_rep_pos ℂ i
  have hit : ξ (GrothendieckRing.of Z) = (d (GrothendieckRing.of Z) : ℂ) := by
    simp only [ξ,d,Z,RingHom.comp_apply,pivotalCharacter_of,fusionFPCharacter_of,
      signedInduction_ratio]
    exact ratio
  let T := forgetClasses (characterEqualityClasses ξ d pos)
  by_cases all : T = ⊤
  · have h := conjugate_eq_of_lifts (C := C) γ (fun i =>
      (show T.mem i from all.symm ▸ (show (⊤ : ClosedSimpleClasses ℂ C).mem i from trivial)))
    exact (p.deficit γ).ne (congrArg Complex.re h)
  have indu : signedInduction C (χ.comp Q) = (B) u := by
    apply signed_induction_of_support
    intro i hi b
    by_contra nonzero
    have occ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nonzero)
    exact all (perfect_closed p.rank perfect T i hi
      ⟨b,(character_eq_positive_iff_constituents ξ d pos Z).mp hit _ occ⟩)
  have r := congrArg (e) indu
  rw [signedInduction,← RingHom.comp_apply,signedDimensionCharacter_pullback,
    pivotalCharacter_of,signedInduction_ratio,signedDimensionCharacter_apply,
    simpleDimension_unit] at r
  rw [r,map_one] at ratio
  exact gt.ne (Complex.ofReal_injective (Complex.ofReal_one.trans ratio))

end SignedDeficit
end CatLib.RankFive

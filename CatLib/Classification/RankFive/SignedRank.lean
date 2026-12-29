/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:50:56 +08:00
-/
module

public import CatLib.Classification.RankFive.QuinticDescent
public import CatLib.Classification.RankFive.DimensionField
public import CatLib.Classification.RankFive.Characters

/-! # The signed descent criterion in rank five

For irrational global Frobenius–Perron dimension, the rank-five
character tables supply every input of the simultaneous mass profile.
In particular any failure of spherical descent has dimension field of
degree two or four.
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
open FusionCenter.Restriction SphericalCharacter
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


variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include rank irr

theorem SignedProfileData.of_rank_five (γ : G) (maximum : ∀ σ : G, (σ (E)).re ≤ (γ (E)).re) :
    SignedProfileData C γ := by
  let := SimpleClass.fintype ℂ (Center (D))
  exact ⟨(signed_row_card rank).trans rank.symm,fp_mem_dimensionField rank irr,
    perron_field rank irr,inductionMass_strict (signed_line_of_dim_one rank irr),maximum⟩

theorem exists_signed_profile : ∃ γ : G, SignedProfileData C γ := by
  let rows := Set.range (fun σ : G => σ.toRingHom.comp (e))
  have hr : rows.Nonempty := ⟨_,1,rfl⟩
  obtain ⟨y,hy,h⟩ := rows.toFinset.exists_max_image (fun χ => (f χ).re)
    (Set.toFinset_nonempty.mpr hr)
  obtain ⟨γ,rfl⟩ := Set.mem_toFinset.mp hy
  refine ⟨γ,SignedProfileData.of_rank_five rank irr γ fun σ => ?_⟩
  simp only [signedQuotientCodegree_conjugate]
  exact h _ (Set.mem_toFinset.mpr ⟨σ,rfl⟩)

/-- A putative counterexample after maximizing the intrinsic dimension. -/
structure SignedDeficit (C : Type*) [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (Cover C))]
    [Fintype (signedGrothendieckRing C →+* ℂ)] (γ : ℂ ≃ₐ[ℚ] ℂ) :
    Prop extends SignedProfileData C γ where
  rank : Fintype.card (SimpleClass C) = 5
  irrational : ¬ IsWeaklyIntegralFusion (C := C) ℂ
  deficit (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (σ (signedQuotientCodegree C (signedDimensionCharacter C))).re < fusionGlobalFPDim (C := C) ℂ

omit rank irr
namespace SignedDeficit
variable {γ : G} (p : SignedDeficit C γ)
include p

theorem lt : p.profile.a p.profile.unit < 1 :=
  p.profile_deficit p.deficit

theorem degree_cases :
    Module.finrank ℚ (dimensionField C) = 2 ∨ Module.finrank ℚ (dimensionField C) = 4 := by
  have lo : 0 < Module.finrank ℚ (dimensionField C) := Module.finrank_pos
  have hi := dimensionField_degree_le_rank C
  rw [p.rank] at hi
  by_contra! nh
  have cases : Module.finrank ℚ (dimensionField C) = 1 ∨
      Module.finrank ℚ (dimensionField C) = 3 ∨ Module.finrank ℚ (dimensionField C) = 5 := by omega
  rcases cases with h|h|h
  · exact p.lt.not_ge (p.profile.one_orbit h)
  · exact p.lt.not_ge (p.profile.cubic (p.full.trans p.rank) h)
  · obtain ⟨σ,he⟩ := p.quintic_conjugate h p.rank
    exact (p.deficit σ).ne (congrArg Complex.re he)

end SignedDeficit
end CatLib.RankFive

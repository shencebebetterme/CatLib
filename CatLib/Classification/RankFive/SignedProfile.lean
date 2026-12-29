/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:37:28 +08:00
-/
module

public import CatLib.Classification.RankFive.Complement
public import CatLib.FusionCategory.Sphericalization.SignedMasses

/-! # The unbraided simultaneous orbit profile

All signed characters index the two mass vectors. There is no choice
of self-dual labels or braiding. Uniqueness of the Perron minimum is
the only place that requires a test on the dimension-one constituents
of the induced unit. See S. Palcoux, *Grothendieck rings of rank 5*,
§§3.1 and 6.1.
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


omit [Fintype (signedGrothendieckRing C →+* ℂ)] in
theorem inductionMass_strict [Fintype (SimpleClass (Center (Cover C)))]
    (triv : ∀ (χ : K) (b : ↥(inducedUnitSupport (C := D))),
      HasTransferCharacter (P) b.1.rep (χ.comp q) →
      fusionFPDim ℂ b.1.rep.1 = 1 → χ.comp q = pivotalCharacter (P))
    (χ : K) (ne : χ ≠ e) : inductionMass C (e) < inductionMass C χ := by
  by_contra! h
  have m : (A) (χ.comp q) ∈ inducedUnitSupport := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [vacuum_induction,(line (P) (S) (χ.comp q)).one]
    exact one_ne_zero
  apply ne
  apply signed_pullback_injective C
  exact (triv χ ⟨_,m⟩ ((line (P) (S) _).dimension_and_transfer (S)).2
    (inductionMass_eq_unit C χ h)).trans (signedDimensionCharacter_pullback C).symm

variable (C)

/-- The category-specific inputs to the orbit comparison. -/
structure SignedProfileData (γ : G) : Prop where
  full : Fintype.card K = Fintype.card I
  mem (i : I) : (fusionFPDim ℂ i.rep : ℂ) ∈ dimensionField C
  perron : dimensionField C = IntermediateField.adjoin ℚ {((F) : ℂ)}
  strict (χ : K) : χ ≠ e → inductionMass C (e) < inductionMass C χ
  maximum (σ : G) : (σ (E)).re ≤ (γ (E)).re

variable {C}

namespace SignedProfileData
open IntermediateField
open scoped IntermediateField
variable {γ : G} (p : SignedProfileData C γ)

include p in
theorem field : dimensionField C = ℚ⟮(inductionMass C (e) : ℂ)⟯ := by
  refine le_antisymm ?_ (adjoin_simple_le_iff.mpr (inductionMass_mem C p.mem (e)))
  rw [p.perron,inductionMass_unit,Complex.ofReal_inv,adjoin_simple_le_iff]
  simpa only [inv_inv] using (ℚ⟮((F) : ℂ)⁻¹⟯).inv_mem (mem_adjoin_simple_self _ _)

include p in
theorem qmin (σ : G) :
    conjugateMass C γ (e) ≤ conjugateMass C γ (J σ (e)) := by
  have h := p.maximum (γ * σ)
  rw [AlgEquiv.mul_apply,signedQuotientCodegree_conjugate C σ] at h
  rw [conjugateMass,conjugateMass,inv_le_inv₀
    (inv_pos.mp (conjugateMass_pos C γ (e))) (inv_pos.mp (conjugateMass_pos C γ _))]
  exact h

/-- The same descent inequalities as in the nondegenerate braided case
now follow by signed character inversion. -/
def profile : MassProfile K where
  unit := e
  «K» := dimensionField C
  finite := dimensionField_finite C
  galois := dimensionField_isAbelianGalois C
  π := J
  x := inductionMass C
  «q» := conjugateMass C γ
  xpos := inductionMass_pos C
  qpos := conjugateMass_pos C γ
  xsum := inductionMass_sum C p.full
  qsum := conjugateMass_sum C p.full γ
  xmem := inductionMass_mem C p.mem
  qmem := conjugateMass_mem C γ
  field_eq := p.field
  xmin := p.strict
  xaction := inductionMass_action C
  qaction := conjugateMass_action C γ
  ratio := induction_ratio_integral C γ
  qmin := p.qmin
  amin := inductionMass_ratio_min C γ
  mixed := induction_mixed_bound C p.full γ

theorem profile_ratio :
    p.profile.a p.profile.unit = (γ (E)).re / (F) := by
  change inductionMass C (e) / conjugateMass C γ (e) = _
  rw [inductionMass_unit,conjugateMass,inv_div_inv]

theorem profile_deficit (deficit : ∀ σ : G, (σ (E)).re < F) :
    p.profile.a p.profile.unit < 1 := by
  rw [profile_ratio,div_lt_one fusionGlobalFPDim_pos]
  exact deficit γ

end SignedProfileData
end CatLib.RankFive

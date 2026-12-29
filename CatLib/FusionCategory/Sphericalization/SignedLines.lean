/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:42:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.GaloisUnitAction
public import CatLib.FusionCategory.Sphericalization.SignedSymmetries
public import CatLib.FusionCategory.Grading.UniversalCharacter
public import CatLib.FusionCategory.Sphericalization.SignedDimensionCharacter
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum
public import CatLib.NumberTheory.FixedField

/-! # Signed characters supported over the tensor unit

Over the unit of the spherical cover, ratios to its pivotal character
multiply on individual fusion channels. They are independent of the
choice of sign, hence factor through the universal grading downstairs.
This is the signed part of Lemma 3.1 of S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*. The argument
works in any rank with trivial universal grading.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace IntrinsicSphericalization
open CentralInvolution InducedUnit FusionCenter IntermediateField
open scoped IntermediateField
attribute [local instance] centerRigid

local notation "V" => Cover C
local notation "p" => coverPivotal C
local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "q" => quotientMap (signClass C + 1)
local notation "b" => signedGrothendieckBasis C

variable [Fintype (SimpleClass (Cover C))]

theorem signed_unit_ratio (χ : K) {Z : Center (Cover C)} (e : Z.1 ≅ 𝟙_ (Cover C))
    (h : ∀ X : V, transfer (p) X Z e.hom = χ (q (GrothendieckRing.of X)) • e.hom)
    (i j l : SimpleClass C) (nz : fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0) :
    let r (t : SimpleClass C) := χ (b t) / simpleDimension C t
    r l = r i * r j := by
  intro r
  let v (X : V) := χ (q (GrothendieckRing.of X))
  let t (s : Bool) (k : SimpleClass C) := (simpleClasses C (s,k)).rep
  have eq (s : Bool) (k : SimpleClass C) :
      v (t s k) / pivotalDimension ℂ (p) (t s k) = r k := by
    rw [← pivotalCharacter_of,← signedDimensionCharacter_pullback,RingHom.comp_apply]
    unfold v t r
    rw [GrothendieckRing.of_iso (signedObjectIso C s k)]
    cases s
    · change χ (q (GrothendieckRing.of (positive C k))) /
        signedDimensionCharacter C (q (GrothendieckRing.of (positive C k))) = _
      rw [← signedGrothendieckBasis_apply,signedDimensionCharacter_apply]
    · change χ (q (GrothendieckRing.of (opposite C (positive C k)))) /
        signedDimensionCharacter C (q (GrothendieckRing.of (opposite C (positive C k)))) = _
      rw [signedQuotient_opposite,← signedGrothendieckBasis_apply,map_neg,map_neg,
        signedDimensionCharacter_apply,neg_div_neg_eq]
  obtain ⟨s,ns⟩ : ∃ s, signMultiplicity C s i j l ≠ 0 := by
    by_contra! none
    apply nz
    rw [← signMultiplicity_add,none,none]
  have occ : fusionMultiplicity ℂ (t false i) (t false j) (t s l) ≠ 0 := by
    unfold t
    rw [fusionMultiplicity_congr ℂ (signedObjectIso C false i) (signedObjectIso C false j)
      (signedObjectIso C s l),cover_multiplicity]
    simpa using ns
  rw [← eq s l,← eq false i,← eq false j]
  exact unit_ratio_on_channel (p) e v h _ _ _ occ

variable [Subsingleton (fusionUniversalGradingGroup ℂ C)]

theorem signed_unit_character (χ : K) {Z : Center (Cover C)} (e : Z.1 ≅ 𝟙_ (Cover C))
    (h : ∀ X : V, transfer (p) X Z e.hom = χ (q (GrothendieckRing.of X)) • e.hom) :
    χ = signedDimensionCharacter C := by
  let r (i : SimpleClass C) := χ (b i) / simpleDimension C i
  let u := fusionUnitClass (C := C) ℂ
  have ru : r u = 1 := by
    unfold r u
    rw [signedGrothendieckBasis_apply,GrothendieckRing.of_iso positiveUnitIso,
      GrothendieckRing.of_unit,map_one,map_one,simpleDimension_unit,div_one]
  have mul (i j l : SimpleClass C) (nz : fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0) :
      r l = r i * r j := signed_unit_ratio χ e h i j l nz
  have inv (i : SimpleClass C) : r i ≠ 0 := by
    have occ : fusionMultiplicity ℂ i.rep (fusionDualClass ℂ i).rep u.rep ≠ 0 := by
      have d : (fusionMultiplicity ℂ i.rep (fusionDualClass ℂ i).rep u.rep : ℤ) = 1 := by
        rw [show u = fusionUnitClass ℂ from rfl,fusionMultiplicity_unit,
          fusionDualClass_involutive ℂ,ite_eq_left rfl]
      exact fun eq => by simp [eq] at d
    exact left_ne_zero_of_mul ((mul _ _ _ occ).symm.trans_ne (ru.trans_ne one_ne_zero))
  let γ : FusionGrading ℂ C ℂˣ := {
    degree i := Units.mk0 (r i) (inv i)
    mul_degree i j l nz := by
      apply Units.ext
      apply mul
      intro eq
      apply nz
      change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ i * fusionClassBasis ℂ j) l = 0
      rw [fusionClassBasis_mul_coeff,eq,Int.ofNat_zero] }
  obtain ⟨f,hf,-⟩ := fusionUniversalGrading_lift ℂ C γ
  have val (i : SimpleClass C) : χ (b i) = signedDimensionCharacter C (b i) := by
    have eq := hf i
    rw [Subsingleton.elim ((fusionUniversalGrading ℂ C).degree i) 1,map_one] at eq
    rw [signedDimensionCharacter_apply]
    exact (div_eq_one_iff_eq (simpleDimension_ne i)).mp (congrArg Units.val eq.symm)
  refine RingHom.ext fun x => ?_
  rw [← (b).sum_repr x,map_sum,map_sum]
  simp only [map_zsmul,val]

theorem signed_of_dim_one {Z : Center (Cover C)} (χ : K)
    (h : HasTransferCharacter (p) Z (χ.comp q)) (one : fusionFPDim ℂ Z.1 = 1) :
    χ.comp q = pivotalCharacter (p) := by
  obtain ⟨f,nf,val⟩ := h
  let := functional_iso_of_positive_dimension_one (fusionFPCharacter ℂ)
    (fun i => by rw [fusionFPCharacter_of];exact fusionFPDim_rep_pos ℂ i)
    (by rw [fusionFPCharacter_of,one]) nf
  rw [signed_unit_character χ (asIso f) val,signedDimensionCharacter_pullback]

omit [Fintype (SimpleClass (Cover C))] in
theorem dimensionField_eq_global_of_trivial_grading :
    dimensionField C = ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ := by
  let F := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
  have inc : F ≤ dimensionField C := adjoin_simple_le_iff.mpr globalFPDim_mem_dimensionField
  refine le_antisymm (adjoin_le_iff.mpr ?_) inc
  rintro _ ⟨i,rfl⟩
  let := dimensionField_finite C
  have alg := le_algebraicClosure ℚ ℂ (dimensionField C)
  have mem : simpleDimension C i ∈ dimensionField C :=
    subset_adjoin ℚ _ (Set.mem_range_self i)
  apply mem_of_fixed_complex F (inc.trans alg) (alg mem)
  intro σ fix
  let := SimpleClass.fintype ℂ (V)
  let := FusionCategory.center ℂ (V)
  let := SimpleClass.fintype ℂ (Center (V))
  have fixV : σ (fusionGlobalFPDim (C := V) ℂ : ℂ) = (fusionGlobalFPDim (C := V) ℂ : ℂ) := by
    rw [globalFPDim_twice C,Complex.ofReal_mul,map_mul,
      fix _ (mem_adjoin_simple_self ℚ _)]
    norm_num [map_ofNat]
  obtain ⟨Z,e,val⟩ := exists_galois_unit_of_fixed_fp (p) (coverPivotal_spherical C) σ fixV
  let χ := σ.toRingHom.comp (signedDimensionCharacter C)
  have eq : χ = signedDimensionCharacter C := by
    apply signed_unit_character χ e
    intro X
    rw [val,RingHom.comp_apply,← RingHom.comp_apply (signedDimensionCharacter C),
      signedDimensionCharacter_pullback,pivotalCharacter_of]
    rfl
  simpa only [χ,RingHom.comp_apply,signedDimensionCharacter_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom] using DFunLike.congr_fun eq (b i)

end IntrinsicSphericalization
end CatLib

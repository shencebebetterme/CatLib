/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:56:25 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.OrdinaryQuotient
public import CatLib.FusionRing.PrincipalQuotientBaseChange
public import CatLib.FusionRing.SignedQuotientBasis

/-! # The two complex sign quotients of the intrinsic spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory RankFour.DualPairCover CentralInvolution
open scoped TensorProduct CatLib.RankFour.DualPairCover.Cover
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The complexified cover decomposes by the two values of its central sign class. -/
def complexCoverSignDecomposition :
    ℂ ⊗[ℤ] GrothendieckRing (Cover C) ≃ₐ[ℂ]
      quotient ((1:ℂ) ⊗ₜ[ℤ] signClass C - 1) × quotient ((1:ℂ) ⊗ₜ[ℤ] signClass C + 1) :=
  baseChangeQuotientProductEquiv ℤ ℂ (signClass C) (signClass_central_involution C).1
    (signClass_central_involution C).2 (isUnit_iff_ne_zero.mpr (by norm_num))

/-- The integral signed Grothendieck ring sets the central sign class to −1. -/
abbrev signedGrothendieckRing := quotient (signClass C + 1)

/-- The complexified cover is the product of the ordinary and signed
complexified Grothendieck algebras. On a lifted object the ordinary projection
forgets the lift and the signed projection takes its residue class. -/
theorem exists_complexOrdinarySignedEquiv :
    ∃ e : ℂ ⊗[ℤ] GrothendieckRing (Cover C) ≃ₐ[ℂ]
        (ℂ ⊗[ℤ] GrothendieckRing C) × (ℂ ⊗[ℤ] signedGrothendieckRing C),
      ∀ (s : ℂ) (X : Cover C), e (s ⊗ₜ[ℤ] GrothendieckRing.of X) =
        (s ⊗ₜ[ℤ] GrothendieckRing.of X.obj, s ⊗ₜ[ℤ] quotientMap (signClass C + 1) (GrothendieckRing.of X)) := by
  obtain ⟨φ,forget⟩ := exists_ordinaryQuotientEquiv C
  let h := signClass_central_involution C
  let U := baseChangeIntegralSignQuotients ℤ ℂ (signClass C) h.1 h.2
    (isUnit_iff_ne_zero.mpr (by norm_num))
  let V := Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) φ.toIntAlgEquiv
  refine ⟨U.trans (AlgEquiv.prodCongr V (AlgEquiv.refl)),?_⟩
  intro s X
  rw [AlgEquiv.trans_apply,show U (s ⊗ₜ[ℤ] GrothendieckRing.of X) = _ from
    baseChangeIntegralSignQuotients_tmul ..]
  apply Prod.ext
  · change s ⊗ₜ[ℤ] φ (quotientMap (signClass C-1) (GrothendieckRing.of X)) = _
    rw [show φ (quotientMap (signClass C-1) (GrothendieckRing.of X)) = _ from forget X]
  · rfl

theorem exists_signedSimpleBasis :
    ∃ B : Module.Basis (SimpleClass C) ℤ (signedGrothendieckRing C), ∀ i,
      B i = quotientMap (signClass C+1) (GrothendieckRing.of (positive C i)) := by
  classical
  let E := simpleClasses C
  let := Fintype.ofEquiv (Bool × SimpleClass C) E
  let D := (simpleBasis (C:=Cover C) ℂ).reindex E.symm
  have row (b : Bool) (i : SimpleClass C) : D (b,i) = GrothendieckRing.of (signedObject C b i) :=
    (Module.Basis.reindex_apply ..).trans ((simpleBasis_apply ℂ _).trans
      (GrothendieckRing.of_iso (signedObjectIso C b i)))
  obtain ⟨B,h⟩ := exists_signedQuotientBasis D (signClass C) (signClass_central_involution C).1
    (signClass_central_involution C).2 (fun i => by rw [row,row,mul_signClass]; rfl)
  exact ⟨B,fun i => (h i).trans (congrArg _ (row false i))⟩

/-- The integral signed quotient is free on the chosen positive simple lifts. -/
def signedGrothendieckBasis : Module.Basis (SimpleClass C) ℤ (signedGrothendieckRing C) :=
  (exists_signedSimpleBasis C).choose

theorem signedGrothendieckBasis_apply (i : SimpleClass C) :
    signedGrothendieckBasis C i = quotientMap (signClass C+1) (GrothendieckRing.of (positive C i)) :=
  (exists_signedSimpleBasis C).choose_spec i

theorem signedQuotient_opposite (X : Cover C) :
    quotientMap (signClass C+1) (GrothendieckRing.of (opposite C X)) =
      -quotientMap (signClass C+1) (GrothendieckRing.of X) := by
  rw [←mul_signClass,map_mul,quotientMap_add_one,mul_neg_one]

/-- Multiplication in the integral signed basis has exactly the signed
structure constants of the spherical cover. -/
theorem signedGrothendieckBasis_mul (i j : SimpleClass C) :
    signedGrothendieckBasis C i * signedGrothendieckBasis C j =
      ∑ l, signedCoefficient C i j l • signedGrothendieckBasis C l := by
  classical
  let e := simpleClasses C
  let := Fintype.ofEquiv (Bool × SimpleClass C) e
  let q := quotientMap (signClass C+1)
  let X := positive C i
  let Y := positive C j
  have split : GrothendieckRing.of X * GrothendieckRing.of Y =
      ∑ z : Bool × SimpleClass C, (signMultiplicity C z.1 i j z.2 : ℤ) •
        GrothendieckRing.of (signedObject C z.1 z.2) := by
    rw [←GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ,←e.sum_comp]
    apply Finset.sum_congr rfl
    rintro ⟨b,l⟩ _
    have f := (fusionMultiplicity_congr ℂ (CategoryTheory.Iso.refl X) (CategoryTheory.Iso.refl Y)
      (signedObjectIso C b l)).trans (cover_multiplicity C false false b i j l)
    change (fusionMultiplicity ℂ X Y _ : ℤ) • _ = _
    rw [GrothendieckRing.of_iso (signedObjectIso C b l),show fusionMultiplicity ℂ X Y (e (b,l)).rep =
      signMultiplicity C b i j l by simpa using f]
  simp_rw [signedGrothendieckBasis_apply]
  change q (GrothendieckRing.of X) * q (GrothendieckRing.of Y) = _
  rw [←map_mul,split,map_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [q,map_zsmul,signedObject,Bool.false_eq_true,ite_false,ite_true,signedQuotient_opposite,
    smul_neg,Finset.sum_neg_distrib,signedCoefficient,sub_smul,Finset.sum_sub_distrib]
  abel

end CatLib.IntrinsicSphericalization

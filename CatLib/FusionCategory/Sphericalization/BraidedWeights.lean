/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:47:31 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BraidedRows
public import CatLib.FusionCategory.Sphericalization.SignedMasses

/-! # Formal codegrees of the signed table for a nondegenerate braiding -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
local notation "F" => fusionGlobalFPDim (C := C) ℂ

variable (C) in
/-- The squared intrinsic dimensions sum to the intrinsic global dimension. -/
def signedGlobal : ℂ := ∑ i : I, simpleDimension C i ^ 2

variable (C) in
/-- Weights of the ordinary dimension character. -/
def perronMass (i : I) : ℝ := fusionFPDim ℂ i.rep ^ 2 / (F)

variable (C) in
/-- Weights of the canonical lifted dimension character. -/
def signedMass (i : I) : ℂ := simpleDimension C i ^ 2 / signedGlobal C

theorem signedGlobal_eq (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    signedGlobal C = categoricalDimOfIso ℂ s :=
  (intrinsicDimension_eq_sum C s).symm

theorem signedGlobal_ne : signedGlobal C ≠ 0 := by
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [signedGlobal_eq s]
  have h := (conjugate_intrinsicDimension_bounds s 1).2.1
  intro z
  simp [z] at h

theorem signedMass_ne (i : I) : signedMass C i ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (simpleDimension_ne _)) signedGlobal_ne

theorem signedMass_sum : ∑ i : I, signedMass C i = 1 := by
  unfold signedMass
  rw [← Finset.sum_div]
  exact div_self signedGlobal_ne

theorem perronGlobal_pos : 0 < (F) := fusionGlobalFPDim_pos

theorem perronMass_pos (i : I) : 0 < perronMass C i :=
  div_pos (pow_pos (fusionFPDim_rep_pos ℂ _) _) perronGlobal_pos

theorem perronMass_sum : ∑ i : I, perronMass C i = 1 := by
  unfold perronMass
  rw [← Finset.sum_div,← fusionGlobalFPDim_eq_sum,div_self perronGlobal_pos.ne']

variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]

theorem signedRow_orth {i j : I} (ne : i ≠ j) :
    ∑ k, signedRow nd i k * conj (signedRow nd j k) = 0 := by
  simp_rw [← signedRow_dual]
  exact signed_cross_character C _ _ ((signedCharacter_bijective nd).injective.ne ne)

omit [Fintype (SimpleClass (Cover C))] in
theorem signedLabel_dimension (i : I) :
    pivotalDimension ℂ (P) (signedLabel nd i).rep.1 = simpleDimension C i ^ 2 := by
  let e := (Center.forget (D)).mapIso (signedLabelIso nd i)
  have eq : pivotalDimension ℂ (P) (signedLabel nd i).rep.1 =
      pivotalDimension ℂ (P) (positive C i ⊗ positive C (fusionDualClass ℂ i)) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := D)).symm (pivotalDimension_iso (P) e)
  have dim (j : I) : pivotalDimension ℂ (P) (positive C j) = simpleDimension C j :=
    coverPivotal_dimension C _
  rw [eq,pivotalDimension_tensor,dim,dim,simpleDimension_dual,pow_two]


theorem pairCharacter_codegree (i : I) :
    dualCodegree (pairCharacter nd i) = 2 * (signedMass C i)⁻¹ := by
  let s := simpleDoubleDualIso (C := C) ℂ
  have h := ((pairCharacter_line nd i).dimension_and_transfer (coverPivotal_spherical C)).1
  rw [signedLabel_dimension,globalPivotalDimension_twice C (P) (coverPivotal_dimension C) s,
    ← signedGlobal_eq] at h
  have d : dualCodegree (pairCharacter nd i) ≠ 0 :=
    fun z => (dualCodegree_positive _).ne' (congrArg Complex.re z)
  rw [signedMass,inv_div,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ (simpleDimension_ne _))).mpr
  exact (mul_comm _ _).trans ((eq_div_iff d).mp h)

theorem signedCharacter_codegree (i : I) :
    signedQuotientCodegree C (signedCharacter nd i) = (signedMass C i)⁻¹ := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [← signedQuotientCodegree_pullback,signedCharacter_pullback,pairCharacter_codegree]

theorem signedRow_norm (i : I) :
    ∑ j, signedRow nd i j * conj (signedRow nd i j) = (signedMass C i)⁻¹ := by
  simp_rw [← signedRow_dual]
  exact signedCharacter_codegree nd i


theorem signedCharacter_unit_column (z : signedGrothendieckRing C) :
    ∑ i, signedMass C i * signedCharacter nd i z =
      (((signedGrothendieckBasis C).repr z (fusionUnitClass ℂ) : ℤ) : ℂ) := by
  let l := Equiv.ofBijective (signedCharacter nd) (signedCharacter_bijective nd)
  let := Fintype.ofEquiv _ l
  rw [← signed_unit_column C (Fintype.card_congr l.symm) z,← l.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    change signedMass C i * signedCharacter nd i z =
      signedCharacter nd i z / signedQuotientCodegree C (signedCharacter nd i)
    rw [signedCharacter_codegree,div_inv_eq_mul,mul_comm]

/-- Vacuum column orthogonality for the signed character table. -/
theorem signedRow_vacuum_sum (j : I) :
    ∑ i, signedMass C i * signedRow nd i j =
      if j = fusionUnitClass ℂ then 1 else 0 := by
  unfold signedRow
  rw [signedCharacter_unit_column]
  simp [Finsupp.single_apply]

theorem signedCharacter_vacuum_integer (z : signedGrothendieckRing C) :
    ∃ n : ℤ, ∑ i, signedMass C i * signedCharacter nd i z = (n : ℂ) :=
  ⟨_,signedCharacter_unit_column nd z⟩

theorem signedCharacter_integral (i : I) (z : signedGrothendieckRing C) :
    IsIntegral ℤ (signedCharacter nd i z) :=
  signed_character_integral C _ z

omit [Fintype (SimpleClass (Cover C))] in
theorem signedLabel_perron (i : I) :
    fusionFPDim ℂ (signedLabel nd i).rep.1 = fusionFPDim ℂ i.rep ^ 2 := by
  let e := (Center.forget (D)).mapIso (signedLabelIso nd i) ≪≫ signedPairUnderlying C i
  have hd : fusionFPDim ℂ ((positive C i)ᘁ : D) = fusionFPDim ℂ (positive C i) := by
    rw [fusionFPDim_iso ℂ (dualIso (positiveRepIso C i)),
      fusionFPDim_dual_rep,fusionFPDim_iso ℂ (positiveRepIso C i)]
  have hd' : fusionFPDim ℂ (positive C i) = fusionFPDim ℂ i.rep :=
    (fusionFPDim_map ℂ (SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C))))
      (fun _ _ => Iso.refl _) (Iso.refl _) (positive C i)).symm
  refine (fusionFPDim_iso ℂ e).trans ?_
  rw [fusionFPDim_tensor,hd,hd',pow_two]


open CentralInvolution

/-- The positive column compares the ordinary and signed weights in the same indexing.
This uses the transfer reciprocity of the two induced-unit constituents. -/
theorem exists_perronColumn : ∃ z : signedGrothendieckRing C,
    ∀ i, signedCharacter nd i z = (perronMass C i : ℂ) / signedMass C i := by
  let ψ := Complex.ofRealHom.comp (fusionFPCharacter (C := D) ℂ)
  refine ⟨signedInduction C ψ,fun i => ?_⟩
  have h := signedInduction_perron C (signedCharacter nd i)
  let := SimpleClass.fintype ℂ (Center (D))
  have lab := (SphericalCharacter.line (P) (coverPivotal_spherical C)
    (pairCharacter nd i)).constituent (coverPivotal_spherical C) (pairCharacter_line nd i)
  rw [signedCharacter_pullback,lab,signedLabel_perron,signedCharacter_codegree,
    div_inv_eq_mul] at h
  rw [perronMass,Complex.ofReal_div]
  exact (eq_div_iff (signedMass_ne _)).mpr h

include nd in
/-- The weights in a conjugate column differ by a signed fusion-ring unit. -/
theorem exists_mass_unit (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ u : (signedGrothendieckRing C)ˣ,
      ∀ i, signedCharacter nd i u = σ (signedMass C i) / signedMass C i := by
  obtain ⟨u,h⟩ := exists_conjugate_unit C σ
  refine ⟨u,fun i => ?_⟩
  rw [h,signedCharacter_codegree,map_inv₀,inv_div_inv]

end CatLib.IntrinsicSphericalization

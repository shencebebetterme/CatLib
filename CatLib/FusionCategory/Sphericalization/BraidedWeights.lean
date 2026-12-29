/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:47:31 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BraidedRows
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Center.LineCodegree
public import CatLib.FusionCategory.Frobenius.FPCodegree
public import CatLib.FusionCategory.Codegree.CharacterBound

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

theorem simpleDimension_ne (i : I) : simpleDimension C i ≠ 0 := by
  obtain ⟨r,hr,h⟩ := positive_rep i
  unfold simpleDimension
  rw [h]
  exact Complex.ofReal_ne_zero.mpr hr.ne'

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

theorem perronGlobal_pos : 0 < (F) := by
  rw [fusionGlobalFPDim_eq_sum]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨fusionUnitClass ℂ, Finset.mem_univ _, pow_pos (fusionFPDim_rep_pos ℂ _) _⟩

theorem perronMass_pos (i : I) : 0 < perronMass C i :=
  div_pos (pow_pos (fusionFPDim_rep_pos ℂ _) _) perronGlobal_pos

theorem perronMass_sum : ∑ i : I, perronMass C i = 1 := by
  unfold perronMass
  rw [← Finset.sum_div,← fusionGlobalFPDim_eq_sum,div_self perronGlobal_pos.ne']

variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]

theorem signedRow_orth {i j : I} (ne : i ≠ j) :
    ∑ k, signedRow nd i k * conj (signedRow nd j k) = 0 := by
  have h := Codegree.cross_character (pairCharacter nd i) (pairCharacter nd j)
  rw [ite_eq_right ((pairCharacter_injective nd).ne ne)] at h
  rw [← (BalancedCover.simpleClasses C).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool] at h
  simp [pairCharacter_signed,SphericalCover.signScalar] at h
  exact h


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


/-- Vacuum column orthogonality for the signed character table. -/
theorem signedRow_vacuum_sum (j : I) :
    ∑ i, signedMass C i * signedRow nd i j =
      if j = fusionUnitClass ℂ then 1 else 0 := by
  by_cases h : j = fusionUnitClass ℂ
  · simp [h,signedRow_unit,signedMass_sum]
  simp only [h,↓reduceIte]
  have r (i : I) : conj (signedRow nd (fusionUnitClass ℂ) i) = simpleDimension C i := by
    rw [← signedRow_dual,signedRow_vacuum,simpleDimension_dual]
  have z := signedRow_orth nd h
  simp_rw [r] at z
  calc
    _ = (∑ i, signedRow nd j i * simpleDimension C i) *
        simpleDimension C j / signedGlobal C := by
      rw [Finset.sum_mul,Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have a := signedS_symm nd i j
      rw [signedS_row,signedS_row] at a
      rw [signedMass,div_mul_eq_mul_div]
      congr 1
      linear_combination simpleDimension C i * a
    _ = 0 := by rw [z,zero_mul,zero_div]

theorem signedCharacter_vacuum_integer (z : signedGrothendieckRing C) :
    ∃ n : ℤ, ∑ i, signedMass C i * signedCharacter nd i z = (n : ℂ) := by
  let r := (signedGrothendieckBasis C).repr z
  refine ⟨r (fusionUnitClass ℂ),?_⟩
  rw [← (signedGrothendieckBasis C).sum_repr z]
  simp only [zsmul_eq_mul,map_sum,map_mul,map_intCast,Finset.mul_sum]
  rw [Finset.sum_comm]

  change ∑ j, ∑ i, signedMass C i * ((r j : ℂ) * signedRow nd i j) = _
  simp_rw [mul_left_comm (signedMass C _) (_ : ℂ),← Finset.mul_sum,signedRow_vacuum_sum nd]
  simp


theorem signedCharacter_integral (i : I) (z : signedGrothendieckRing C) :
    IsIntegral ℤ (signedCharacter nd i z) := by
  rw [← (signedGrothendieckBasis C).sum_repr z]
  simp only [zsmul_eq_mul,map_sum,map_mul,map_intCast]
  exact IsIntegral.sum _ fun j _ => (isIntegral_intCast _).mul (signedRow_integral nd i j)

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
  let := SimpleClass.fintype ℂ (Center (D))
  let ψ := Complex.ofRealHom.comp (fusionFPCharacter (C := D) ℂ)
  obtain ⟨b,m⟩ := line_of_character (P) (coverPivotal_spherical C) ψ
  refine ⟨quotientMap (signClass C + 1) (of b.rep.1),fun i => ?_⟩
  have v := (pairCharacter_line nd i).reciprocity (coverPivotal_spherical C) m
  have h : dualCodegree ψ = 2 * ((F) : ℂ) := by
    rw [show dualCodegree ψ = _ from Frobenius.Tower.OrbitDegree.fp_codegree,
      globalFPDim_twice,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have val : ψ (of (signedLabel nd i).rep.1) = (fusionFPDim ℂ i.rep ^ 2 : ℝ) := by
    simp [ψ,signedLabel_perron]

  rw [h,val,pairCharacter_codegree] at v
  have d : ((F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr perronGlobal_pos.ne'
  change pairCharacter nd i (of b.rep.1) = _
  rw [perronMass,Complex.ofReal_div,div_eq_mul_inv (_ / _),div_mul_eq_mul_div]
  apply (eq_div_iff d).mpr
  linear_combination v / 2


include nd in
/-- The weights in a conjugate column differ by a signed fusion-ring unit. -/
theorem exists_mass_unit (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ u : (signedGrothendieckRing C)ˣ,
      ∀ i, signedCharacter nd i u = σ (signedMass C i) / signedMass C i := by
  let := SimpleClass.fintype ℂ (Center (D))
  obtain ⟨b,_,⟨u,hu⟩,h⟩ := exists_signedGaloisUnit_of_automorphism C σ.toRingEquiv
  refine ⟨u,fun i => ?_⟩
  rw [hu,h,signedCharacter_codegree,map_inv₀,inv_div_inv]
  rfl

end CatLib.IntrinsicSphericalization

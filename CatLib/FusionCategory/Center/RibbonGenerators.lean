/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:18:08 +08:00
-/
module

public import CatLib.Modular.RibbonMatrixUnitary
public import CatLib.FusionCategory.Center.GaussSums

/-! # Normalized modular generators of a spherical Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped ComplexConjugate Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "t" => twistScalar ℂ r

/-- The normalized positive Hopf-link matrix in the basis of central simples. -/
def centerNormalizedS : Matrix L L ℂ := Matrix.of fun i j => r.sMatrix ℂ i j / D

include hs ht

theorem centerGaussSum_eq_dimension : ribbonGaussSum r = D := by
  let := FusionCategory.ofExisting ℂ C
  simpa only [ribbonGaussSum, ribbonTrace_id_eq_ribbonSimpleDimension, mul_comm] using
    FusionCenter.center_gaussSum p hs r ht

theorem centerGaussSum_real : conj (ribbonGaussSum r) = ribbonGaussSum r := by
  rw [centerGaussSum_eq_dimension p hs r ht,map_sum]
  simp only [map_pow,sphericalDimension_real p hs]

/-- Equality in the Gauss sum norm bound for the actual center. -/
theorem centerGaussSum_mass : ∑ i : L, ‖ribbonSimpleDimension r i‖^2 = ‖ribbonGaussSum r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    ribbonSimpleDimension_real,centerGaussSum_real p hs r ht,←sq]
  rw [centerGaussSum_eq_dimension p hs r ht]
  simpa only [ribbonTrace_id_eq_ribbonSimpleDimension] using center_ribbon_globalDimension_square p r ht
    (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)

/-- The normalized matrices of a spherical center satisfy the braid relation
between inversion and the inverse categorical twist. -/
theorem centerNormalizedS_twistRelation [DecidableEq L] :
    centerNormalizedS p r * diagonal (fun i => (t i)⁻¹) * centerNormalizedS p r =
      diagonal t * centerNormalizedS p r * diagonal t := by
  ext i j
  conv_lhs => rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (∑ k, (r.sMatrix ℂ i k / D * (t k)⁻¹) * (r.sMatrix ℂ k j / D)) =
    t i * (r.sMatrix ℂ i j / D) * t j
  have nz := sphericalGlobalDimension_ne_zero p hs
  calc
    _ = (∑ k, (r.sMatrix ℂ i k * (t k)⁻¹) * r.sMatrix ℂ k j) / D^2 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by
      rw [sMatrix_inverseTwist_sMatrix,centerGaussSum_real p hs r ht,centerGaussSum_eq_dimension p hs r ht]
      field_simp

local notation "S" => centerNormalizedS p r

/-- The normalized Hopf-link matrix of every complex spherical Drinfeld
center is unitary, including centers with nonpositive simple dimensions. -/
theorem centerNormalizedS_unitary : Sᴴ * S = 1 := by
  let g := ribbonGaussSum r
  have dg : D = g := (centerGaussSum_eq_dimension p hs r ht).symm
  have gn : g ≠ 0 := dg ▸ sphericalGlobalDimension_ne_zero p hs
  have rg : conj g = g := centerGaussSum_real p hs r ht
  have eq : S = g⁻¹ • r.sMatrix ℂ := by ext i j; change _ / D = g⁻¹ * _; rw [dg]; ring
  rw [eq,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    ribbonMatrix_unitary_of_gauss_mass r gn (centerGaussSum_mass p hs r ht),smul_smul,smul_smul]
  have scal : star g⁻¹ * g⁻¹ * (↑(‖g‖ ^ 2) : ℂ) = 1 := by
    rw [Complex.star_def,map_inv₀,rg,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,rg]
    field_simp
  rw [scal,one_smul]

/-- Squaring inversion permutes the simple labels by charge conjugation. -/
theorem centerNormalizedS_sq_apply (i j : L) :
    (S^2) i j = (1 : Matrix L L ℂ) (fusionDualClass ℂ i) j := by
  let a := fusionDualClass ℂ i
  have dr : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
  calc
    _ = (Sᴴ * S) a j := by
      rw [pow_two,Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro k _
      congr 1
      change r.sMatrix ℂ i k / D = conj (r.sMatrix ℂ k (fusionDualClass ℂ i) / D)
      rw [map_div₀,dr,sMatrix_dual_right,Complex.conj_conj,sMatrix_swap]
    _ = _ := congrArg (fun M : Matrix L L ℂ => M a j) (centerNormalizedS_unitary p hs r ht)

/-- Inversion has fourth power one. -/
theorem centerNormalizedS_pow_four : S^4 = 1 := by
  ext i j
  rw [show 4 = 2+2 by decide,pow_add,Matrix.mul_apply]
  simp only [centerNormalizedS_sq_apply p hs r ht,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,fusionDualClass_involutive ℂ i]

/-- The matrices satisfy the second defining relation of the modular group. -/
theorem centerNormalizedS_mul_inverseTwist_cube :
    (S * diagonal (fun i => (t i)⁻¹))^3 = S^2 := by
  let T := diagonal t
  let U := diagonal (fun i => (t i)⁻¹)
  have tu : T * U = 1 := by
    ext i j
    simp only [T,U,diagonal_mul_diagonal]
    have tn (k : L) : t k ≠ 0 := fun z => by have eq := ribbonTwist_norm_one r k; simp [z] at eq
    simp [Matrix.diagonal_apply,Matrix.one_apply,tn]
  calc
    (S*U)^3 = (S*U*S) * U * S * U := by simp [pow_succ,mul_assoc]
    _ = (T*S*T) * U * S * U := by rw [centerNormalizedS_twistRelation p hs r ht]
    _ = T * S^2 * U := by
      rw [show (T*S*T)*U = (T*S)*(T*U) by simp [mul_assoc],tu,mul_one,pow_two,mul_assoc T]
    _ = S^2 := by
      ext i j
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul,centerNormalizedS_sq_apply p hs r ht,Matrix.one_apply]
      by_cases e : fusionDualClass ℂ i = j
      · subst j; simp only [↓reduceIte,ribbonTwist_dual,mul_one]; apply mul_inv_cancel₀
        exact fun z => by have eq := ribbonTwist_norm_one r i; simp [z] at eq
      · simp [e]

/-- Every one-dimensional character of the center is a unique normalized
categorical Hopf-link row. -/
theorem centerHopfCharacter_bijective : Function.Bijective (hopfLinkCharacter r) := by
  let := FusionCategory.ofExisting ℂ (Center C)
  let d := ribbonSimpleDimension r
  have unit : S * Sᴴ = 1 := mul_eq_one_comm.mp (centerNormalizedS_unitary p hs r ht)
  have inj : Function.Injective (hopfLinkCharacter r) := by
    intro i j eq
    by_contra ne
    have proportional (k : L) : d j * S i k = d i * S j k := by
      have ev := DFunLike.congr_fun eq (GrothendieckRing.of k.rep)
      rw [hopfLinkCharacter_simple, hopfLinkCharacter_simple,
        ribbonTrace_id_eq_ribbonSimpleDimension, ribbonTrace_id_eq_ribbonSimpleDimension,
        div_eq_div_iff (ribbonSimpleDimension_ne_zero r i) (ribbonSimpleDimension_ne_zero r j)] at ev
      change d j * (r.sMatrix ℂ i k / D) = d i * (r.sMatrix ℂ j k / D)
      rw [← mul_div_assoc,← mul_div_assoc,mul_comm (d j),mul_comm (d i)]
      exact congrArg (· / D) ev
    have h : d j * ((S * Sᴴ) i i) = d i * ((S * Sᴴ) j i) := by
      simp only [Matrix.mul_apply,Finset.mul_sum,←mul_assoc,proportional]
    rw [unit,Matrix.one_apply_eq,Matrix.one_apply_ne (Ne.symm ne),mul_one,mul_zero] at h
    exact ribbonSimpleDimension_ne_zero r j h
  exact ⟨inj,characters_exhaustive (simpleBasis (C := Center C) ℂ) (hopfLinkCharacter r) inj rfl⟩

end CatLib.FusionCenter

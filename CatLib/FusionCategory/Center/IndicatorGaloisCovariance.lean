/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:31:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonGaloisSymmetry
public import CatLib.Modular.IndicatorGaloisTwists

/-! # Reduction of Galois twist covariance to winding-one trace formulas -/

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
local notation "S" => centerNormalizedS p r
local notation "K" => (centerNormalizedS p r)ᴴ
local notation "t" => twistScalar ℂ r
include hs ht

/-- For the positive Hopf-link convention a central strand of positive
winding uses the conjugate matrix. Taking adjoints in the braid relation
gives the corresponding matrix identity. -/
theorem centerAdjointS_twistRelation :
    K * diagonal t * K = diagonal (fun i => (t i)⁻¹) * K * diagonal (fun i => (t i)⁻¹) := by
  let T := diagonal t
  let U := diagonal (fun i : L => (t i)⁻¹)
  have tu : Tᴴ = U := by
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => (Complex.inv_eq_conj (ribbonTwist_norm_one r i)).symm)
  have ut : Uᴴ = T := by rw [←tu,Matrix.conjTranspose_conjTranspose]
  have eq := congrArg Matrix.conjTranspose (centerNormalizedS_twistRelation p hs r ht)
  change (S * U * S)ᴴ = (T * S * T)ᴴ at eq
  simpa only [Matrix.conjTranspose_mul,tu,ut,←mul_assoc] using eq

/-- The squared twist rule needs only the winding-one sum at lengths 1 and
a+1. At the latter length the a-th power of the inverse rotation equals
one positive rotation times the twist. This is the second trace identity
below. The one-output trace gives the first identity. -/
theorem center_twist_square_of_winding_one {σ : ℂ ≃+* ℂ} {π : Equiv.Perm L} {ε : L → ℂ} {a : ℕ}
    (columns : ∀ i j, σ (S j i) = ε i * S j (π i))
    (powers : ∀ i, σ (t i) = t i^a) (n : L → ℕ)
    (base : ∀ i, (K *ᵥ (fun j => t j * (n j : ℂ))) i = (t i)⁻¹ * n i)
    (trace : ∀ i, σ ((S *ᵥ (fun j => (t j)⁻¹ ^ (a+1) * (n j : ℂ))) i) =
      t i * (K *ᵥ (fun j => t j^(a+1) * (n j : ℂ))) i)
    (i : L) (ni : n i ≠ 0) : t (π i) = t i^(a^2) := by
  let f (m : ℕ) (j : L) := t j^m * (n j : ℂ)
  let b (m : ℕ) (j : L) := (t j)⁻¹^m * (n j : ℂ)
  have nz (j : L) : t j ≠ 0 := fun z => by have eq := ribbonTwist_norm_one r j; simp [z] at eq
  have dr : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
  have kin (i j : L) : K i j = S (fusionDualClass ℂ j) i := by
    change conj (r.sMatrix ℂ j i / D) = r.sMatrix ℂ (fusionDualClass ℂ j) i / D
    rw [sMatrix_dual_left,map_div₀,dr]
  have send (x y : L → ℂ) (value : ∀ j, σ (x j) = y j) (i : L) :
      σ ((K *ᵥ x) i) = ε i * (K *ᵥ y) (π i) := by
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.mul_sum,kin,columns,value,mul_assoc]
  have row : (K *ᵥ f 1) = b 1 := by funext j; simpa only [f,b,pow_one] using base j
  have ev := send (f 1) (f a) (fun j => by simp [f,powers]) i
  rw [row] at ev
  have first : b a i = ε i * (K *ᵥ f a) (π i) := by simpa only [b,pow_one,map_mul,map_inv₀,
    powers,map_natCast,inv_pow] using ev
  let T := diagonal t
  let U := diagonal (fun i : L => (t i)⁻¹)
  have translated : U *ᵥ f (a+1) = f a := by
    funext j; rw [Matrix.mulVec_diagonal]
    change (t j)⁻¹ * (t j^(a+1) * _) = _
    dsimp only [f]
    field_simp [nz j]; ring
  have last := send (S *ᵥ b (a+1)) (T *ᵥ K *ᵥ f (a+1))
    (fun j => by rw [Matrix.mulVec_diagonal]; exact trace j) i
  have un : K *ᵥ (S *ᵥ b (a+1)) = b (a+1) := by rw [Matrix.mulVec_mulVec,centerNormalizedS_unitary p hs r ht,
    Matrix.one_mulVec]
  have braid : K *ᵥ (T *ᵥ K *ᵥ f (a+1)) = U *ᵥ (K *ᵥ f a) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      centerAdjointS_twistRelation p hs r ht,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,translated]
  rw [un,braid,Matrix.mulVec_diagonal] at last
  change σ (b (a+1) i) = ε i * ((t (π i))⁻¹ * (K *ᵥ f a) (π i)) at last
  rw [mul_left_comm,←first] at last
  have bn : b a i ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz i))) (by exact_mod_cast ni)
  apply inv_injective
  apply mul_right_cancel₀ bn
  rw [←last]
  simp only [b,map_mul,map_pow,map_inv₀,powers,map_natCast,← inv_pow,←pow_mul,pow_succ]
  ring

end CatLib.FusionCenter

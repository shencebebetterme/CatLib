/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:32:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.FiberMultiplier

/-! # Projective action on any homogeneous component of a subgroup bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P Q : SubgroupDatum h}

variable (M : Bimod P.alg Q.alg) {x y : G}

def leftMap (a : P.H) (p : a.val*x = y) : fiber M x →ₗ[k] fiber M y where
  toFun := left M a p
  map_add' u v := by unfold left; erw [pureTensor_add_right, map_add]
  map_smul' := left_smul M a p

def rightMap (a : Q.H) (p : x*a.val = y) : fiber M x →ₗ[k] fiber M y where
  toFun := right M a p
  map_add' u v := by unfold right; erw [pureTensor_add_left, map_add]
  map_smul' := right_smul M a p

theorem left_inj (a : P.H) (p : a.val*x = y) : Function.Injective (leftMap M a p) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ z => by_contra fun nz =>
    left_ne_zero M a p nz z)

theorem right_inj (a : Q.H) (p : x*a.val = y) : Function.Injective (rightMap M a p) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ z => by_contra fun nz =>
    right_ne_zero M a p nz z)

def leftEquiv (a : P.H) (p : a.val*x = y) : fiber M x ≃ₗ[k] fiber M y :=
  LinearEquiv.ofBijective (leftMap M a p) ⟨left_inj M a p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective (left_inj M a p))
        (LinearMap.finrank_le_finrank_of_injective
          (left_inj M a⁻¹ (show (a⁻¹).val*y = x by rw [← p]; simp))))).mp (left_inj M a p)⟩

def rightEquiv (a : Q.H) (p : x*a.val = y) : fiber M x ≃ₗ[k] fiber M y :=
  LinearEquiv.ofBijective (rightMap M a p) ⟨right_inj M a p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective (right_inj M a p))
        (LinearMap.finrank_le_finrank_of_injective
          (right_inj M a⁻¹ (show y*(a⁻¹).val = x by rw [← p]; simp))))).mp (right_inj M a p)⟩

variable (g : G)
local notation "K" => stabilizer P Q g
local notation "s" => source P Q g
local notation "t" => target P Q g

def operator (a : K) : fiber M g ≃ₗ[k] fiber M g :=
  (leftEquiv M ((s) a) (translate P Q g a)).trans (rightEquiv M ((t) a) rfl).symm

local notation "π" => operator M g

theorem operator_spec (a : K) (v : fiber M g) :
    left M ((s) a) (translate P Q g a) v = right M ((t) a) rfl ((π) a v) :=
  ((rightEquiv M ((t) a) rfl).apply_symm_apply _).symm


/-- The degree-g projective representation in Lemma 3.3 with its direct multiplier. -/
theorem operator_mul (a b : K) (v : fiber M g) :
    (π) a ((π) b v) = (scalar P Q g a b : k) • (π) (a*b) v := by
  have q : g*((t) a).val*((t) b).val = g*((t) (a*b)).val := by rw [map_mul,mul_assoc]; rfl
  have p : ((s) a).val*(g*((t) b).val) = g*((t) (a*b)).val := by
    rw [← mul_assoc,translate P Q g a,q]
  have r : g*((t) a*(t) b).val = g*((t) (a*b)).val := by rw [map_mul]
  have w : ((s) a*(s) b).val*g = g*((t) (a*b)).val := by
    rw [← map_mul,translate]
  have z := left_assoc M ((s) a) ((s) b) (translate P Q g b) p w v
  have m := middle_assoc M ((s) a) ((t) b) (translate P Q g a) q rfl p ((π) b v)
  rw [operator_spec, right_assoc M _ _ rfl q r] at m
  simp only [← map_mul (s) a b] at z
  simp only [← map_mul (t) a b] at m
  rw [operator_spec M g (a*b), operator_spec M g b,
    ← inv_smul_smul₀ (Units.ne_zero (ω ((s) a) g ((t) b)))
      (left M ((s) a) p (right M ((t) b) rfl ((π) b v))), ← m] at z
  simp only [smul_smul] at z
  apply right_inj M ((t) (a*b)) rfl
  change right M _ _ _ = right M _ _ _
  rw [right_smul, scalar, Units.val_div_eq_div_val, div_eq_inv_mul, mul_smul]
  apply (smul_right_injective _ (Units.ne_zero
    (conjugationCochain ω g a b * Q.ψ ((t) a) ((t) b))))
  dsimp only
  rw [smul_inv_smul₀ (Units.ne_zero _), z]
  congr 1
  simp only [Units.val_mul,conjugationCochain,div_eq_mul_inv,Units.val_inv_eq_inv_val]
  change _ = (ω a b g : k) * (_ * ((ω g (rightConjugation g a) (rightConjugation g b) : k) * _))
  ac_rfl


/-- Rescaling the lifts realizes the paper's printed cocycle literally. -/
theorem rescaled_mul (n : IsNormalizedAssociator ω) (a b : K) (v : fiber M g) :
    (gauge P Q g a : k) • (π) a ((gauge P Q g b : k) • (π) b v) =
      (printedMultiplier P Q g a b : k) • (gauge P Q g (a*b) : k) • (π) (a*b) v := by
  rw [map_smul, operator_mul, printed_comparison P Q g n]
  simp only [smul_smul, ← Units.val_mul]
  congr 2
  rw [Natale.boundary, mul_assoc (scalar _ _ _ _ _), div_mul_cancel]
  ac_rfl

omit [Finite G] in
theorem printed_cocycle (n : IsNormalizedAssociator ω) (a b c : K) :
    printedMultiplier P Q g a b * printedMultiplier P Q g (a*b) c =
      printedMultiplier P Q g b c * printedMultiplier P Q g a (b*c) := by
  simp only [printed_comparison P Q g n]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (scalar P Q g b c), scalar_cocycle]
  congr 1
  simp only [Natale.boundary, mul_assoc a b c]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

end CatLib.TwistedGradedVec.SubgroupDatum

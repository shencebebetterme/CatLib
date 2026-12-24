/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:08:11 +08:00
-/
module

public import CatLib.LinearAlgebra.TensorTrace

/-! # Multiplicativity of Schatten norms on pure tensors -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder TensorProduct
open TensorProduct Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I J : Type*}

namespace WeightedLp
variable [Fintype I] [Fintype J]

theorem norm_product (f : I → ℂ) (g : J → ℂ) :
    ‖fun ij : I × J => f ij.1 * g ij.2‖ = ‖f‖ * ‖g‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rintro ⟨i,j⟩
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm f i) (norm_le_pi_norm g j) (norm_nonneg _) (norm_nonneg _)
  by_cases n : g = 0
  · simp [n]
  let r := ‖fun ij : I × J => f ij.1 * g ij.2‖
  rw [← le_div_iff₀ (norm_pos_iff.mpr n),
    pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  rw [le_div_iff₀ (norm_pos_iff.mpr n),mul_comm]
  by_cases e : f i = 0
  · rw [e,norm_zero,mul_zero]; exact norm_nonneg _
  rw [← le_div_iff₀ (norm_pos_iff.mpr e),
    pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro j
  rw [le_div_iff₀ (norm_pos_iff.mpr e),mul_comm,← norm_mul]
  exact norm_le_pi_norm (fun ij : I × J => f ij.1 * g ij.2) (i,j)

theorem lp_product {w : I → ℝ} {v : J → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j) (a : ℝ) (f : I → ℂ) (g : J → ℂ) :
    lp (fun ij : I × J => w ij.1 * v ij.2) a (fun ij => f ij.1 * g ij.2) =
      lp w a f * lp v a g := by
  by_cases h : a = 0
  · subst a
    rw [lp_zero,lp_zero,lp_zero,norm_product]
  simp only [lp,ite_eq_right h,Fintype.sum_prod_type,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [← Real.mul_rpow (sum_nonneg (fun i _ => mul_nonneg (hw i).le
    (Real.rpow_nonneg (norm_nonneg _) _))) (sum_nonneg (fun j _ => mul_nonneg (hv j).le
    (Real.rpow_nonneg (norm_nonneg _) _))),sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

end WeightedLp

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) (hu : IsPositiveTrace u)

namespace PartialFrame

def tensor (F : PartialFrame I A) (G : PartialFrame J B) (ht : IsPositiveTrace t)
    (hu : IsPositiveTrace u) : PartialFrame (I × J) (A ⊗[ℂ] B) where
  vec ij := F.vec ij.1 ⊗ₜ[ℂ] G.vec ij.2
  nonzero ij := ht.tmul_ne_zero hu (F.nonzero _) (G.nonzero _)
  partial_iso ij := by
    rw [star_tmul,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      F.partial_iso,G.partial_iso]
  left := by
    intro ij kl n
    rw [star_tmul,Algebra.TensorProduct.tmul_mul_tmul]
    by_cases h : ij.1 = kl.1
    · rw [G.left (fun e => n (Prod.ext h e)),tmul_zero]
    rw [F.left h,zero_tmul]
  right := by
    intro ij kl n
    rw [star_tmul,Algebra.TensorProduct.tmul_mul_tmul]
    by_cases h : ij.1 = kl.1
    · rw [G.right (fun e => n (Prod.ext h e)),tmul_zero]
    rw [F.right h,zero_tmul]

variable (F : PartialFrame I A) (G : PartialFrame J B)

theorem tensor_mass : (F.tensor G ht hu).mass (tensorTrace t u) =
    fun ij => F.mass t ij.1 * G.mass u ij.2 := by
  ext ij
  change (tensorTrace t u (star (F.vec ij.1 ⊗ₜ[ℂ] G.vec ij.2) *
    (F.vec ij.1 ⊗ₜ[ℂ] G.vec ij.2))).re = _
  rw [star_tmul,Algebra.TensorProduct.tmul_mul_tmul,tensorTrace_tmul]
  change (t (F.source _) * u (G.source _)).re = _
  rw [← F.mass_cast ht,← G.mass_cast hu,← Complex.ofReal_mul,Complex.ofReal_re]

theorem tensor_combine [Fintype I] [Fintype J] (f : I → ℂ) (g : J → ℂ) :
    F.combine f ⊗ₜ[ℂ] G.combine g =
      (F.tensor G ht hu).combine (fun ij => f ij.1 * g ij.2) := by
  rw [combine_eq,combine_eq,combine_eq,sum_tmul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [tmul_sum]
  exact sum_congr rfl fun j _ => by rw [← smul_tmul',tmul_smul,smul_smul]; rfl

end PartialFrame

theorem IsPositiveTrace.schatten_tmul [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : A) (y : B) :
    (ht.tensor hu).schatten a (x ⊗ₜ[ℂ] y) = ht.schatten a x * hu.schatten a y := by
  let D := ht.expansion x
  let E := hu.expansion y
  conv_lhs =>
    rw [← D.combine,← E.combine,D.frame.tensor_combine ht hu E.frame,
      (ht.tensor hu).schatten_combine ha,D.frame.tensor_mass ht hu E.frame]
  exact WeightedLp.lp_product (D.frame.mass_pos ht) (E.frame.mass_pos hu) _ _ _

end CatLib

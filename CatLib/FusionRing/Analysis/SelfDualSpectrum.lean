/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:07:13 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierVerlinde
public import CatLib.FusionRing.Analysis.CoefficientBounds

/-! # Character bounds and the scale of a self-dual Fourier pair

Self-duality forces the weights to be the intrinsic dimensions. The
Jones coefficient is the positive square root of the global dimension.
This gives the entrywise bound of Liu, Palcoux and Wu, Proposition 8.2(3).
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

namespace FusionAlgebraBasis
variable (B : FusionAlgebraBasis I A)
local notation "b" => B.basis
local notation "d" => B.dimension

/-- The positive character dominates every algebra character in modulus. -/
theorem character_bound (χ : A →ₐ[ℂ] ℂ) (i : I) : ‖χ (b i)‖ ≤ d i := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => ‖χ (b k)‖ / d k) ⟨B.unit,mem_univ _⟩
  have pj : 0 < ‖χ (b j)‖ / d j := by
    apply lt_of_lt_of_le _ (hj B.unit (mem_univ _))
    rw [B.basis_unit,map_one,norm_one]
    exact div_pos one_pos (B.dimension_pos _)
  let c := ‖χ (b j)‖ / d j
  have q (k : I) : ‖χ (b k)‖ ≤ c * d k :=
    (div_le_iff₀ (B.dimension_pos k)).mp (hj k (mem_univ _))
  have p : 0 < ‖χ (b j)‖ := by simpa using (lt_div_iff₀ (B.dimension_pos j)).mp pj
  apply le_of_mul_le_mul_right _ p
  calc
    _ = ‖∑ k, (B.coeff i j k : ℂ) • χ (b k)‖ := by
      rw [← norm_mul,← map_mul,B.expand,map_sum]
      simp only [map_smul]
    _ ≤ ∑ k, ‖(B.coeff i j k : ℂ) • χ (b k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, c * (B.coeff i j k * d k) := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_smul,Complex.norm_of_nonneg (B.coeff_nonneg _ _ _),mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (q k) (B.coeff_nonneg _ _ _)
    _ = _ := by
      rw [← Finset.mul_sum,← B.dimension_mul,mul_left_comm c,div_mul_cancel₀ _
        (B.dimension_pos j).ne']

end FusionAlgebraBasis

namespace FourierPair.SelfDual
variable {P : FourierPair I A} (D : P.SelfDual)
local notation "Q" => P.canonical
local notation "b" => P.canonical.atom
local notation "d" => P.canonical.weight

include D in
theorem weights_multiplicative : (Q).weights.Multiplicative := by
  have e : D.toFunctions (P.fourier 1) = (P.scale : ℂ) • FusionBialgebra.point P.unit := by
    rw [D.interchange,map_one]
    change star (P.fourier.symm (star 1)) = _
    rw [star_one,P.jones,star_smul,Complex.star_def,Complex.conj_ofReal,
      FusionBialgebra.point_star]
  apply (Q).multiplicative_iff_square.mpr
  refine ⟨(P.scale : ℂ)^2,?_⟩
  apply (show Function.Injective D.toFunctions from D.toFunctions.injective)
  change D.toFunctions (P.normalize.fourier 1 * P.normalize.fourier 1) =
    D.toFunctions (_ • P.normalize.fourier 1)
  rw [P.normalize_fourier,map_mul,map_smul,map_smul,map_smul,e,smul_mul_assoc,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,FusionBialgebra.point_mul,FusionBialgebra.point_self,
    one_smul,pow_two,mul_smul]

include D in
theorem weight_dimension (i : I) : d i = (Q).fusionBasis.dimension i :=
  (Q).multiplicative_iff_norm.mp D.weights_multiplicative i

include D in
theorem scale_sq : P.scale^2 = ∑ i, d i ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow,Complex.ofReal_sum,← (Q).mass_eq,P.canonical_mass,
    FourierPair.dimension,D.mass_eq,P.unit_trace]
  rw [mul_div_cancel_right₀ _ (P.point_mass _).ne']

theorem S_bound (k j : I) : ‖D.S k j‖ ≤ d k * d j / P.scale := by
  let χ := (Pi.evalAlgHom ℂ (fun _ : I => ℂ) k).comp D.toFunctions.toAlgEquiv.toAlgHom
  have e := (Q).fusionBasis.character_bound χ j
  rw [← D.weight_dimension] at e
  change ‖D.toFunctions ((Q).atomBasis j) k‖ ≤ _ at e
  rw [(Q).atomBasis_apply] at e
  have t := congrArg norm (D.S_weight k j)
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg P.scale_pos.le,
    Complex.norm_of_nonneg ((Q).weight_pos k).le] at t
  rw [le_div_iff₀ P.scale_pos,mul_comm _ P.scale,t,mul_comm (d k)]
  exact mul_le_mul_of_nonneg_right e ((Q).weight_pos k).le

theorem S_row_sq (k : I) : ∑ j, ‖D.S k j‖ ^ 2 = 1 := by
  have e := congrArg (fun M : Matrix I I ℂ => M k k) (mem_unitaryGroup_iff.mp D.S_unitary)
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Matrix.one_apply,ite_true] at e
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.sq_norm,Complex.ofReal_one] using e

end FourierPair.SelfDual
end CatLib

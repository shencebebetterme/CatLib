/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:01:44 +08:00
-/
module

public import CatLib.FusionRing.Analysis.SelfDualMatrix
public import CatLib.FusionRing.Analysis.DualJones

/-! # The Verlinde formula for a self-dual fusion bialgebra

Theorem 2.43 of Liu, Palcoux and Wu. Using the normalized fusion basis
at any scale gives a factor of the Jones coefficient in the diagonal.
At scale one this is the formula in the paper.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

namespace FourierPair

def fusionMatrix (P : FourierPair I A) (j : I) : Matrix I I ℂ :=
  (P.fusionBasis.left j).map Complex.ofReal

namespace SelfDual
variable {P : FourierPair I A} (D : P.SelfDual)
local notation "Q" => P.canonical
local notation "b" => P.canonical.atom

theorem S_mul_fusionMatrix (j k i : I) :
    (D.S * P.fusionMatrix j) k i = D.toFunctions (b j) k * D.S k i := by
  have e : b j * b i = ∑ l, P.fusionMatrix j l i • b l := by
    have h := P.fusionBasis.expand j i
    change (Q).atomBasis j * (Q).atomBasis i =
      ∑ l, P.fusionMatrix j l i • (Q).atomBasis l at h
    simpa only [(Q).atomBasis_apply] using h
  have t : (D.S * P.fusionMatrix j) k i =
      (Q).atomBasis.repr (D.transform (b j * b i)) k := by
    rw [Matrix.mul_apply,e]
    simp only [map_sum,map_smul,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,S_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  apply mul_left_cancel₀ P.scale_ne
  rw [t,(Q).atomBasis_coord,D.transform_apply,map_mul,mul_left_comm (P.scale : ℂ)
    (D.toFunctions (b j) k),D.S_weight]
  change _ * (((P.scale : ℂ)⁻¹ • P.fourier.symm (P.fourier _)) k * _) = _
  rw [LinearEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    ← mul_assoc,← mul_assoc,mul_inv_cancel₀ P.scale_ne,one_mul,mul_assoc]

theorem eigenvalue (k j : I) : D.toFunctions (b j) k =
    (P.scale : ℂ) * D.S k j / ((Q).weight k : ℂ) := by
  rw [D.S_weight,mul_div_cancel_right₀ _ ((Q).weight_ne_zero k)]

/-- Simultaneous diagonalization of the left regular action. -/
theorem verlinde [DecidableEq I] (j : I) :
    D.S * P.fusionMatrix j * D.Sᴴ =
      diagonal fun k => (P.scale : ℂ) * D.S k j / ((Q).weight k : ℂ) := by
  have e : D.S * P.fusionMatrix j = diagonal (D.toFunctions (b j)) * D.S := by
    ext k i
    rw [D.S_mul_fusionMatrix,Matrix.diagonal_mul]
  rw [e,mul_assoc,← star_eq_conjTranspose,mem_unitaryGroup_iff.mp D.S_unitary,mul_one]
  exact congrArg diagonal (funext fun k => D.eigenvalue k j)

theorem verlinde_of_scale_one [DecidableEq I] (h : P.scale = 1) (j : I) :
    D.S * P.fusionMatrix j * D.Sᴴ =
      diagonal fun k => D.S k j / ((Q).weight k : ℂ) := by
  simp only [D.verlinde,h,Complex.ofReal_one,one_mul]

theorem fusion_coeff (j i l : I) :
    (P.fusionBasis.coeff j i l : ℂ) =
    ∑ k, (P.scale : ℂ) * D.S k j * D.S k i * star (D.S k l) / ((Q).weight k : ℂ) := by
  have e : P.fusionMatrix j = D.Sᴴ * (D.S * P.fusionMatrix j) := by
    rw [← mul_assoc,← star_eq_conjTranspose,mem_unitaryGroup_iff'.mp D.S_unitary,one_mul]
  change P.fusionMatrix j l i = _
  rw [e,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [conjTranspose_apply,D.S_mul_fusionMatrix,D.eigenvalue]
  ring

end SelfDual
end FourierPair

namespace FusionBialgebra
variable {P : FusionBialgebra I A} (D : P.toFourierPair.SelfDual)
include D

theorem dualSchur_of_selfDual : P.DualSchur := D.dual_schur

/-- With literal trace preservation as in Definitions 2.36–2.37,
self-duality at canonical normalization forces a single point. -/
theorem subsingleton_of_selfDual : Subsingleton I := by
  have h : P.integral 1 = 1 := D.mass_eq.trans P.trace_one
  have one (i : I) : i = P.unit := by
    by_contra hi
    let f (j : I) := (P.weight j : ℂ)^2
    have t : f P.unit < ∑ j, f j := by
      have p (j : I) : 0 < f j := pow_pos (Complex.zero_lt_real.mpr (P.weight_pos j)) 2
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ P.unit)]
      exact lt_add_of_pos_left _ (Finset.sum_pos (fun j _ => p j)
        ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩)
    rw [show f P.unit = 1 by simp [f,P.weight_unit],← P.mass_eq,h] at t
    exact lt_irrefl _ t
  exact ⟨fun i j => (one i).trans (one j).symm⟩

end FusionBialgebra
end CatLib

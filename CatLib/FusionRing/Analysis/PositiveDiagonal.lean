/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:04:14 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DualFourier
public import CatLib.LinearAlgebra.PositiveSlice

/-! # The diagonal criterion for dual Schur positivity

Proposition 3.5 of Liu, Palcoux and Wu. The diagonal has the inverse
Fourier weights as coefficients. In the standard construction these
are the reciprocal Frobenius–Perron dimensions. We implement the
positive slice on the algebraic tensor product and keep track of the
conjugation in the second leg, including for non-self-dual atoms.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped TensorProduct Classical
open TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)
local notation "b" => P.atom

def diagonal : A →ₗ[ℂ] A ⊗[ℂ] A where
  toFun x := ∑ i, P.fourier.symm x i • (b i ⊗ₜ[ℂ] b i)
  map_add' x y := by simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]; rfl

theorem diagonal_atom (i : I) :
    P.diagonal (b i) = (P.weight i : ℂ)⁻¹ • (b i ⊗ₜ[ℂ] b i) := by
  change ∑ j, P.fourier.symm (b i) j • (b j ⊗ₜ[ℂ] b j) = _
  rw [P.inverse_atom,Finset.sum_eq_single i]
  · rw [Pi.smul_apply,point_self,smul_eq_mul,mul_one]
  · intro j _ h; simp [point_apply,h]
  · simp

theorem diagonal_star (x : A) : P.diagonal (star x) = star (P.diagonal x) := by
  change (∑ i, P.fourier.symm (star x) i • (b i ⊗ₜ[ℂ] b i)) =
    star (∑ i, P.fourier.symm x i • (b i ⊗ₜ[ℂ] b i))
  rw [← Equiv.sum_comp P.dual (fun i => P.fourier.symm (star x) i • (b i ⊗ₜ[ℂ] b i))]
  simp only [star_sum,star_smul,star_tmul,P.atom_star,P.inverse_star,P.dual_involutive _]

/-- Positivity of the map, tested on squares. -/
def PositiveDiagonal : Prop := ∀ a : A, ∃ z, P.diagonal (star a * a) = star z * z

theorem dualConvolution_sum (x y : A) : P.dualConvolution x y =
    ∑ i, (P.fourier.symm x i * P.fourier.symm y i * (P.weight i : ℂ)) • b i := by
  rw [dualConvolution,expand_points (P.fourier.symm x * _),map_sum]
  simp only [map_smul,P.fourier_point,Pi.mul_apply,smul_smul]

/-- A compression of the diagonal by a tensor in the second leg. -/
theorem diagonal_slice (x y : A) :
    traceSlice A P.trace (star ((1 : A) ⊗ₜ[ℂ] star (P.conjugate y)) *
      P.diagonal x * ((1 : A) ⊗ₜ[ℂ] star (P.conjugate y))) =
      P.dualConvolution x (star y * y) := by
  rw [P.dualConvolution_sum]
  simp only [diagonal,LinearMap.coe_mk,AddHom.coe_mk,star_tmul,star_one,star_star,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,map_sum,map_smul,traceSlice_tmul,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.trace_positive.1,← mul_assoc,P.atom_square,conjugate,← P.star_squareFunction,
    Pi.star_apply,star_star,mul_assoc]
  rfl

theorem dualSchur_of_diagonal (h : P.PositiveDiagonal) : P.DualSchur := by
  let := Module.Finite.equiv P.fourier
  intro x y
  obtain ⟨z,e⟩ := h x
  rw [← P.diagonal_slice,e]
  let a := (1 : A) ⊗ₜ[ℂ] star (P.conjugate y)
  have hb (i j : I) :
      P.trace (star (P.atomBasis i) * P.atomBasis j) = if i = j then 1 else 0 := by
    rw [P.atomBasis_apply,P.atomBasis_apply,P.atom_orthonormal]
  have g := P.trace_positive.traceSlice_positive P.atomBasis hb (z * a)
  rw [star_mul,mul_assoc,← mul_assoc (star z),← mul_assoc] at g
  exact g

end CatLib.FusionBialgebra

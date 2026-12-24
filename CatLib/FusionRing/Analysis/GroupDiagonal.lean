/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:51:10 +08:00
-/
module

public import CatLib.FusionRing.Analysis.PositiveYoung

/-! # Positive diagonals for weighted finite group algebras

A Gram decomposition of the reciprocal weights gives an explicit
sum of squares in the tensor product. In particular every standard
finite group algebra has dual Young with constant one.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Finset TensorProduct
open scoped Classical TensorProduct
set_option maxHeartbeats 700000
variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (P : FusionBialgebra I A)
local notation "b" => P.atom

theorem positiveDiagonal_of_gram (v : J → I → ℂ)
    (h : ∀ i j, P.diagonal (star (b i)*b j) =
      (∑ r, star (v r i)*v r j) • ((star (b i)*b j) ⊗ₜ[ℂ] (star (b i)*b j))) :
    P.PositiveDiagonal := by
  let : FiniteDimensional ℂ A := Module.Finite.equiv P.fourier
  intro x
  let a := P.atomBasis.repr x
  let f (r : J) := ∑ i, (a i * v r i) • (b i ⊗ₜ[ℂ] b i)
  obtain ⟨z,hz⟩ := (P.trace_positive.tensor P.trace_positive).square_sum f
  refine ⟨z,?_⟩
  rw [← hz,← P.atomBasis.sum_repr x]
  simp only [f,a,P.atomBasis_apply,star_sum,star_smul,sum_mul,mul_sum,smul_mul_assoc,
    mul_smul_comm,map_sum,map_smul,h,sum_smul,smul_sum,smul_smul,star_mul,
    star_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  congr 1
  ring

variable [Group I]

theorem positiveDiagonal_group (prod : ∀ i j, star (b i)*b j = b (i⁻¹*j))
    (c : J → ℝ) (hc : ∀ r, 0 ≤ c r) (χ : J → I → ℂ)
    (h : ∀ i j, (P.weight (i⁻¹*j) : ℂ)⁻¹ = ∑ r, (c r : ℂ) * star (χ r i) * χ r j) :
    P.PositiveDiagonal := by
  apply P.positiveDiagonal_of_gram (fun r i => (Real.sqrt (c r) : ℂ) * χ r i)
  intro i j
  rw [prod,P.diagonal_atom,h]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [star_mul,show star (Real.sqrt (c r) : ℂ) = (Real.sqrt (c r) : ℂ) by simp]
  have e : (Real.sqrt (c r) : ℂ) ^ 2 = c r := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hc r)]
  linear_combination -star (χ r i) * χ r j * e

theorem dualYoung_group [FiniteDimensional ℂ A]
    (prod : ∀ i j, star (b i)*b j = b (i⁻¹*j)) (w : ∀ i, P.weight i = 1) :
    P.DualYoung := by
  apply P.dualYoung_of_positiveDiagonal
  apply P.positiveDiagonal_group prod (fun _ : Unit => 1) (fun _ => zero_le_one) (fun _ _ => 1)
  simp [w]

end CatLib.FusionBialgebra

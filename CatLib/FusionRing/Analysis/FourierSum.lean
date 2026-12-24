/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:52:02 +08:00
-/
module

public import CatLib.FusionRing.Analysis.PerronWeights

/-! # The image of the constant function

Proportionality of the square of the Fourier sum is equivalent to
multiplicativity of the weights. In one direction, strict positivity
of the right regular matrix forces a common left eigenvector.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionAlgebraBasis.Weights
open scoped Classical ComplexOrder
open Finset Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A]
  {B : FusionAlgebraBasis I A} (w : B.Weights)
local notation "b" => B.basis
local notation "S" => w.fourier 1

theorem sum_expr : S = ∑ i, (w.value i : ℂ) • b i := by simp [w.fourier_eq]

theorem mass_eq : w.integral 1 = ∑ i, (w.value i : ℂ)^2 := by simp [integral]

theorem mass_pos : 0 < w.integral 1 := by
  have : Nonempty I := ⟨B.unit⟩
  rw [w.mass_eq]
  exact sum_pos (fun i _ => pow_pos (Complex.zero_lt_real.mpr (w.pos i)) 2) univ_nonempty

theorem sum_coord (i : I) : (b).repr (S) i = (w.value i : ℂ) := by
  simp only [w.sum_expr,map_sum,map_smul,Finset.sum_apply',Finsupp.smul_apply,
    Module.Basis.repr_self_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',mem_univ,ite_true]

theorem sum_trace : B.trace (S) = 1 := by
  rw [trace,Module.Basis.coord_apply,w.sum_coord,w.unit,Complex.ofReal_one]

theorem sum_square_coord (k : I) :
    (b).repr ((S) * (S)) k = ((B.rightSum w.value *ᵥ w.value) k : ℂ) := by
  rw [w.sum_expr]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,B.coeff_eq,
    Matrix.mulVec, dotProduct,rightSum,Matrix.sum_apply,Matrix.smul_apply,right_apply,
    Complex.ofReal_sum,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable [StarModule ℂ A]

theorem sum_star : star (S) = S := by
  rw [w.star_fourier]
  simp
  rfl

variable {w}

theorem Multiplicative.basis_sum (h : w.Multiplicative) (i : I) :
    b i * (S) = (w.value i : ℂ) • (S) := by
  apply (b).repr.injective
  ext k
  rw [map_smul,Finsupp.smul_apply,w.sum_coord,smul_eq_mul,w.sum_expr]
  have e : ∑ j, B.coeff i j k * w.value j = w.value i * w.value k :=
    congrFun (w.multiplicative_iff.mp h i) k
  rw [← Complex.ofReal_mul,← e]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,Finset.sum_apply',
    Finsupp.smul_apply,smul_eq_mul,B.coeff_eq,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Multiplicative.sum_basis (h : w.Multiplicative) (i : I) :
    (S) * b i = (w.value i : ℂ) • (S) := by
  have e := congrArg star (h.basis_sum (B.dual i))
  rwa [star_mul,w.sum_star,B.star_basis,B.dual_dual,star_smul,w.dual,
    Complex.star_def,Complex.conj_ofReal,w.sum_star] at e

theorem Multiplicative.sum_central (h : w.Multiplicative) (x : A) : Commute (S) x := by
  change (S) * x = x * (S)
  rw [← (b).sum_repr x]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,h.sum_basis,h.basis_sum]

theorem Multiplicative.sum_linear (h : w.Multiplicative) (x : A) :
    x * (S) = w.integral (w.fourier.symm x) • (S) := by
  conv_lhs => rw [← (b).sum_repr x]
  change _ = (∑ i, (w.value i : ℂ)^2 * w.fourier.symm x i) • (S)
  rw [Finset.sum_smul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,h.basis_sum,smul_smul,w.inverse_eq,pow_two,
    mul_assoc,mul_div_cancel₀ _ (w.ne i),mul_comm]

theorem Multiplicative.sum_square (h : w.Multiplicative) :
    (S) * (S) = w.integral 1 • (S) := by
  rw [h.sum_linear,LinearEquiv.symm_apply_apply]

variable (w)

theorem multiplicative_iff_square :
    w.Multiplicative ↔ ∃ c : ℂ, (S) * (S) = c • (S) := by
  refine ⟨fun h => ⟨_,h.sum_square⟩,?_⟩
  rintro ⟨c,e⟩
  apply w.multiplicative_of_eigen (r := c.re)
  ext k
  have t := w.sum_square_coord k
  rw [e,map_smul,Finsupp.smul_apply,w.sum_coord,smul_eq_mul] at t
  simpa using congrArg Complex.re t.symm

end CatLib.FusionAlgebraBasis.Weights

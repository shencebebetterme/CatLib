/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:41:59 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Bialgebra

/-! # Real nonnegative fusion bases

Liu, Palcoux and Wu, Definitions 2.1–2.2. Nonnegative real structure
constants suffice. There is no integrality assumption on the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexOrder Classical

/-- A complex fusion algebra in the sense of Liu, Palcoux and Wu.
The distinguished basis is orthonormal for the coefficient of the unit. -/
structure FusionAlgebraBasis (I A : Type*) [Ring A] [Algebra ℂ A] [StarRing A] where
  basis : Module.Basis I ℂ A
  unit : I
  basis_unit : basis unit = 1
  dual : Equiv.Perm I
  star_basis : ∀ i, star (basis i) = basis (dual i)
  nonneg : ∀ i j k, 0 ≤ basis.repr (basis i * basis j) k
  unit_coeff : ∀ i j, basis.repr (basis i * basis j) unit = if i = dual j then 1 else 0

namespace FusionAlgebraBasis
variable {I A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (B : FusionAlgebraBasis I A)
local notation "b" => B.basis

theorem dual_dual (i : I) : B.dual (B.dual i) = i :=
  (b).injective (by rw [← B.star_basis,← B.star_basis,star_star])

theorem dual_unit : B.dual B.unit = B.unit :=
  (b).injective (by rw [← B.star_basis,B.basis_unit,star_one])

def coeff (i j k : I) : ℝ := ((b).repr (b i * b j) k).re

theorem coeff_nonneg (i j k : I) : 0 ≤ B.coeff i j k :=
  (Complex.nonneg_iff.mp (B.nonneg i j k)).1

theorem coeff_eq (i j k : I) : (b).repr (b i * b j) k = (B.coeff i j k : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (B.nonneg i j k)).2.symm

def trace : A →ₗ[ℂ] ℂ := (b).coord B.unit

theorem trace_basis (i : I) : B.trace (b i) = if i = B.unit then 1 else 0 := by
  simp [trace,Module.Basis.coord_apply,Finsupp.single_apply]

theorem orthogonal (i j : I) : B.trace (star (b i) * b j) = if i = j then 1 else 0 := by
  rw [B.star_basis,trace,Module.Basis.coord_apply,B.unit_coeff,EmbeddingLike.apply_eq_iff_eq]

theorem trace_coeff (x : A) (i : I) : B.trace (star (b i) * x) = (b).repr x i := by
  have h : B.trace.comp (LinearMap.mulLeft ℂ (star (b i))) = (b).coord i := by
    apply (b).ext
    intro j
    change B.trace (star (b i) * b j) = (b).repr (b j) i
    rw [B.orthogonal,Module.Basis.repr_self]
    simp [Finsupp.single_apply,eq_comm]
  exact DFunLike.congr_fun h x

variable [Fintype I]

theorem trace_comm (x y : A) : B.trace (x * y) = B.trace (y * x) := by
  rw [← (b).sum_repr x,← (b).sum_repr y]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have eq : i = B.dual j ↔ j = B.dual i := by
    constructor <;> rintro rfl <;> exact (B.dual_dual _).symm
  simp only [trace,Module.Basis.coord_apply,B.unit_coeff,eq,smul_eq_mul]
  ring

theorem expand (i j : I) : b i * b j = ∑ k, (B.coeff i j k : ℂ) • b k := by
  simp_rw [← B.coeff_eq]
  exact ((b).sum_repr _).symm

variable [StarModule ℂ A]
theorem coeff_frobenius (i j k : I) : B.coeff i j k = B.coeff (B.dual i) k j := by
  apply Complex.ofReal_injective
  rw [← B.coeff_eq,← B.coeff_eq,← B.trace_coeff,← B.trace_coeff]
  rw [B.star_basis i |>.symm,← mul_assoc (star (b j))]
  rw [show star (b j) * star (b i) = star (b i * b j) by rw [star_mul]]
  conv_rhs => rw [B.expand]
  simp only [star_sum,star_smul,Complex.star_def,Complex.conj_ofReal,Finset.sum_mul,smul_mul_assoc,
    map_sum,map_smul,B.orthogonal,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [B.trace_coeff,B.coeff_eq]


theorem trace_star (x : A) : B.trace (star x) = star (B.trace x) := by
  rw [← (b).sum_repr x]
  have e (i : I) : B.dual i = B.unit ↔ i = B.unit := by
    rw [← B.dual_unit,EmbeddingLike.apply_eq_iff_eq,B.dual_unit]
  simp only [star_sum,star_smul,B.star_basis,map_sum,map_smul,B.trace_basis,e,
    smul_eq_mul,star_mul',apply_ite star,star_one,star_zero]

theorem trace_square (x : A) :
    B.trace (star x * x) = ∑ i, (Complex.normSq ((b).repr x i) : ℂ) := by
  rw [show star x = star (∑ i, (b).repr x i • b i) from congrArg star ((b).sum_repr x).symm]
  simp only [star_sum,star_smul,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,B.trace_coeff,
    smul_eq_mul,Complex.star_def,Complex.normSq_eq_conj_mul_self]

theorem trace_positive : IsPositiveTrace B.trace := by
  refine ⟨B.trace_comm,B.trace_star,fun x nx => ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, (b).repr x j ≠ 0 := by
    by_contra! h
    exact nx ((b).repr.injective (by ext i; simp [h]))
  refine ⟨∑ i, Complex.normSq ((b).repr x i),
    Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩, ?_⟩
  rw [B.trace_comm,B.trace_square,Complex.ofReal_sum]

end FusionAlgebraBasis
end CatLib

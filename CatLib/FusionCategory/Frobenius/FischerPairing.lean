/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:14:17 +08:00
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

/-! # The factorial pairing on polynomials

Monomials are orthogonal and the weight is the product of the factorials
of the exponents. Multiplication and differentiation are adjoint, as are
linear substitutions by transposed matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fischer
open Finset MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K]
local notation "P" => MvPolynomial ι K

def weight (a : ι →₀ ℕ) : ℕ := ∏ i, (a i).factorial

theorem weight_pos (a : ι →₀ ℕ) : 0 < weight a :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)

theorem weight_succ (a : ι →₀ ℕ) (i : ι) :
    weight (a + Finsupp.single i 1) = weight a * (a i + 1) := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => (a j).factorial)
    (mem_univ i), Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  have h : ∏ j ∈ univ.erase i, ((a + Finsupp.single i 1 : ι →₀ ℕ) j).factorial =
      ∏ j ∈ univ.erase i, (a j).factorial := by
    refine prod_congr rfl fun j hj => ?_
    simp [Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]
  rw [h]
  ac_rfl

def inner : P →ₗ[K] P →ₗ[K] K :=
  (basisMonomials ι K).constr K fun a => (weight a : K) • lcoeff _ a

theorem inner_monomial_one (a : ι →₀ ℕ) (f : P) :
    inner (monomial a 1) f = weight a * f.coeff a := by
  rw [inner, show (monomial a 1 : P) = basisMonomials _ _ a by rw [coe_basisMonomials],
    Module.Basis.constr_basis]
  rfl

theorem inner_monomial (a : ι →₀ ℕ) (c : K) (f : P) :
    inner (monomial a c) f = c * (weight a * f.coeff a) := by
  rw [show (monomial a c : P) = c • monomial a 1 by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, LinearMap.smul_apply, inner_monomial_one, smul_eq_mul]

theorem inner_symm (f g : P) : inner f g = inner g f := by
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => simp [hf, hh]
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | add g h hg hh => simp [hg, hh]
    | monomial b d =>
      rw [inner_monomial, inner_monomial, coeff_monomial, coeff_monomial]
      by_cases e : a = b
      · subst b; simp [mul_left_comm, mul_comm]
      · simp [e, Ne.symm e]

theorem inner_ext [CharZero K] {f g : P} (h : ∀ q : P, inner q f = inner q g) : f = g := by
  ext a
  have e := h (monomial a 1)
  rw [inner_monomial_one, inner_monomial_one] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (weight_pos a).ne') e

theorem inner_mul_X (f g : P) (i : ι) :
    inner (f * X i) g = inner f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => simp [add_mul, hf, hh]
  | monomial a c =>
    rw [X, monomial_mul_monomial, mul_one, inner_monomial, inner_monomial, coeff_pderiv,
      weight_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ac_rfl

theorem inner_one (g : P) : inner 1 g = g.coeff 0 := by
  simpa [weight] using inner_monomial_one 0 g

variable (T : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) (A : ι → ι → K)

theorem chain_rule (h : ∀ i, T (X i) = ∑ j, A i j • (X j : P)) (f : P) (j : ι) :
    pderiv j (T f) = ∑ i, A i j • T (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algHom_C]
  | add f g hf hg => simp [hf, hg, smul_add, sum_add_distrib]
  | mul_X f i ih =>
    have e : pderiv j (T (X i)) = C (A i j) := by
      rw [h]
      simp [map_sum, Pi.single_apply, smul_eq_C_mul]
    rw [map_mul, pderiv_mul, ih, e, sum_mul]
    simp only [pderiv_mul, map_add, map_mul, smul_add, sum_add_distrib, pderiv_X, Pi.single_apply,
      smul_eq_C_mul, mul_assoc]
    congr 1
    simp [mul_ite, mul_comm]

theorem constant_subst (h : ∀ i, T (X i) = ∑ j, A i j • (X j : P)) (f : P) :
    (T f).coeff 0 = f.coeff 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algHom_C]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i _ =>
    rw [← constantCoeff_eq, ← constantCoeff_eq]
    simp [h, map_sum, smul_eq_C_mul]

theorem adjoint (U : P →ₐ[K] P) (ht : ∀ i, T (X i) = ∑ j, A i j • (X j : P))
    (hu : ∀ j, U (X j) = ∑ i, A i j • (X i : P)) (f g : P) :
    inner (U f) g = inner f (T g) := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C c =>
    rw [algHom_C]
    change inner (monomial 0 c) g = inner (monomial 0 c) (T g)
    rw [inner_monomial, inner_monomial, constant_subst T A ht]
  | add f h hf hh => simp [hf, hh]
  | mul_X f j ih =>
    rw [map_mul, hu, mul_sum, inner_mul_X, chain_rule T A ht, map_sum, map_sum,
      LinearMap.sum_apply]
    simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, inner_mul_X, ih]

end CatLib.Frobenius.Fischer

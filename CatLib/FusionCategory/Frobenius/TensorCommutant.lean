/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:05:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteBicommutant
public import CatLib.FusionCategory.Frobenius.WordOrbits
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Schur–Weyl spanning for a finite product of general linear groups

Use polynomial density of the invertible tuples and the finite group
bicommutant theorem. Combining this with integral straightening gives the
valuation-ring result for each balanced summand of Lemma 5.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset MvPolynomial
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] {d n : I → ℕ} {K : Type*} [Field K]

abbrev Matrices (d : I → ℕ) (K : Type*) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) K

def tensorPower (n : I → ℕ) (g : Matrices d K) :
    Matrix (Words d n) (Words d n) K :=
  Matrix.of fun b c => ∏ i, ∏ j, g i (b i j) (c i j)

def coords (g : Matrices d K) (x : Slot d) : K := g x.1 x.2.1 x.2.2

theorem eval_histogram (b c : Words d n) (g : Matrices d K) :
    eval (coords g) (monomial (histogram (b, c)) 1) = tensorPower n g b c := by
  simp [histogram, monomial_sum_one, eval_monomial, coords, tensorPower]

def regular (d : I → ℕ) (K : Type*) [Field K] : MvPolynomial (Slot d) K :=
  ∏ i, (Matrix.of fun a b : Fin (d i) => (X (⟨i, a, b⟩ : Slot d) :
    MvPolynomial (Slot d) K)).det

theorem eval_regular (g : Matrices d K) :
    eval (coords g) (regular d K) = ∏ i, (g i).det := by
  rw [regular, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext a b
  exact eval_X (f := coords g) (⟨i, a, b⟩ : Slot d)

variable [CharZero K]

theorem gl_dense {p q : MvPolynomial (Slot d) K}
    (h : ∀ g : Matrices d K, (∀ i, (g i).det ≠ 0) →
      eval (coords g) p = eval (coords g) q) : p = q := by
  have hn : regular d K ≠ 0 := by
    intro hz
    have he := eval_regular (d := d) (K := K) (fun _ => 1)
    simp [hz] at he
  refine mul_left_cancel₀ hn (MvPolynomial.funext fun x => ?_)
  let g : Matrices d K := fun i => Matrix.of fun a b => x ⟨i, a, b⟩
  change eval (coords g) _ = eval (coords g) _
  rw [map_mul, map_mul, eval_regular]
  by_cases hg : ∀ i, (g i).det ≠ 0
  · rw [h g hg]
  push Not at hg
  obtain ⟨i, hi⟩ := hg
  rw [prod_eq_zero (mem_univ i) hi, zero_mul, zero_mul]

/-- Commuting with all invertible tuples forces membership in the span
of the place permutations, with no stable-range restriction. -/
theorem schur_weyl (A : Matrix (Words d n) (Words d n) K)
    (h : ∀ g : Matrices d K, (∀ i, (g i).det ≠ 0) →
      A * tensorPower n g = tensorPower n g * A) :
    A ∈ Submodule.span K (Set.range (tensorOp (n := n) K d)) := by
  apply FiniteBicommutant.mem_span (action K d n)
  intro B hB
  obtain ⟨L, hL⟩ := orbit_functional B hB
  ext b c
  have he : (∑ a, A b a • (monomial (histogram (a, c)) 1 : MvPolynomial (Slot d) K)) =
      ∑ a, A a c • (monomial (histogram (b, a)) 1 : MvPolynomial (Slot d) K) := by
    apply gl_dense
    intro g hg
    have hh := congrArg (fun M => M b c) (h g hg)
    simp only [Matrix.mul_apply] at hh
    simp only [map_sum, MvPolynomial.smul_eval, eval_histogram]
    simpa only [mul_comm] using hh
  have hh := congrArg L he
  simp only [map_sum, map_smul, hL, smul_eq_mul] at hh
  simpa only [Matrix.mul_apply, mul_comm] using hh

theorem integral_commutant {w : AbsoluteValue K ℝ≥0} (hw : IsNonarchimedean w)
    (A : Matrix (Words d n) (Words d n) K)
    (h : ∀ g : Matrices d K, (∀ i, (g i).det ≠ 0) →
      A * tensorPower n g = tensorPower n g * A)
    (hm : ∀ b c, w (A b c) ≤ 1)
    (L : Matrix (Words d n) (Words d n) K →ₗ[K] K)
    (hL : ∀ σ, w (L (tensorOp K d (n := n) σ)) ≤ 1) : w (L A) ≤ 1 :=
  integral_evaluation hw (schur_weyl A h) hm L hL

end CatLib.Frobenius.PlacePermutation

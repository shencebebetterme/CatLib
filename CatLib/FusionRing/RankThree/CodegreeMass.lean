/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.Casimir
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # The squared mass of the three formal codegrees

The three characters form an orthogonal character table with weights q.
Consequently the Casimir eigenvalues are the reciprocals of these weights.
The coefficients of the codegree cubic determine their second moment.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankThree.Parameters

open Matrix Polynomial
open scoped Matrix

/-- Three fusion characters orthogonal with weights q have Casimir eigenvalues
1/q. The weight squares therefore have the forced mass from Proposition 5.1. -/
theorem codegree_mass (p : Parameters) (R : Matrix (Fin 3) (Fin 3) ℂ) (q : Fin 3 → ℂ)
    (hu : ∀ a, R a 0 = 1)
    (hm : ∀ a i j, R a i * R a j = ∑ k, (selfDualTable p.k p.l p.m p.n i j k : ℂ) * R a k)
    (hg : ∀ i j, ∑ a, q a * R a i * R a j = if i = j then 1 else 0) :
    ∑ a, q a ^ 2 = 1 - 2 * (p.b : ℂ) / p.c := by
  classical
  let S := R.transpose * diagonal q
  have hS (i j) : S i j = R j i * q j := Matrix.mul_diagonal _ _ _ _
  have inv₁ : S * R = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, hS, Matrix.one_apply, mul_comm (R _ i) (q _)] using hg i j
  have inv₂ : R * S = 1 := mul_eq_one_comm.mp inv₁
  let f (a : Fin 3) := ∑ i, R a i ^ 2
  have recip (a) : f a * q a = 1 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A a a) inv₂
    simp only [Matrix.mul_apply, hS, Matrix.one_apply_eq] at h
    simpa only [f, Finset.sum_mul, pow_two, mul_assoc] using h
  have eig (a) : f a = 3 + ((p.l : ℂ) + p.m) * R a 1 + ((p.k : ℂ) + p.n) * R a 2 := by
    have h1 := hm a 1 1
    have h2 := hm a 2 2
    norm_num [selfDualTable, Fin.sum_univ_three, hu] at h1 h2
    simp only [f, Fin.sum_univ_three, hu, pow_two]
    linear_combination h1 + h2
  let NX := p.leftX.map (Int.castRingHom ℂ)
  let NY := p.leftY.map (Int.castRingHom ℂ)
  let M := p.casimirMatrix.map (Int.castRingHom ℂ)
  have eigenX : R * NX = diagonal (fun a => R a 1) * R := by
    ext a j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, hm]
    apply Finset.sum_congr rfl
    intro k _
    change R a k * (p.leftX k j : ℂ) = _
    rw [(p.multiplication_matrices k j).1]
    push_cast
    ring
  have eigenY : R * NY = diagonal (fun a => R a 2) * R := by
    ext a j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, hm]
    apply Finset.sum_congr rfl
    intro k _
    change R a k * (p.leftY k j : ℂ) = _
    rw [(p.multiplication_matrices k j).2]
    push_cast
    ring
  have hM : M = (3:ℂ) • 1 + ((p.l : ℂ) + p.m) • NX + ((p.k : ℂ) + p.n) • NY := by
    ext i j
    simp only [M, casimirMatrix, NX, NY, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split <;> simp
  have conj : R * M = diagonal f * R := by
    rw [hM, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, eigenX, eigenY]
    ext a j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, eig]
    ring
  have spec : (diagonal f).charpoly = M.charpoly := by
    calc
      _ = ((R * M) * S).charpoly := by rw [conj, Matrix.mul_assoc, inv₂, Matrix.mul_one]
      _ = (S * (R * M)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc, inv₁, Matrix.one_mul]
  rw [Matrix.charpoly_diagonal, show M.charpoly = _ from p.casimirMatrix.charpoly_map (Int.castRingHom ℂ),
    p.casimir_charpoly] at spec
  have ev (t : ℂ) :
      (t - f 0)*(t - f 1)*(t - f 2) = t^3 - (p.b : ℂ)*t^2 + (p.c : ℂ)*t - (p.c : ℂ) := by
    have h := congrArg (Polynomial.eval t) spec
    simpa [Fin.prod_univ_three, codegreePolynomial] using h
  have prod : f 0 * f 1 * f 2 = (p.c : ℂ) := by simpa using ev 0
  have pairs : f 0*f 1 + f 0*f 2 + f 1*f 2 = (p.c : ℂ) := by linear_combination (ev 1 - ev (-1)) / 2
  have roots : f 0 + f 1 + f 2 = (p.b : ℂ) := by linear_combination -(ev 1 + ev (-1)) / 2 - prod
  have nz (a) : f a ≠ 0 := left_ne_zero_of_mul_eq_one (recip a)
  have hq (a) : q a = (f a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact recip a)
  rw [Fin.sum_univ_three, hq, hq, hq, ← prod, ← roots]
  field_simp [nz]
  linear_combination (f 0*f 1 + f 0*f 2 + f 1*f 2 + f 0*f 1*f 2) * (pairs - prod)

end CatLib.RankThree.Parameters

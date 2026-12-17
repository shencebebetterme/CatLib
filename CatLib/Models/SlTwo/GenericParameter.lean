/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:39:01 +08:00
-/
module

public import CatLib.Models.SlTwo.WeylString
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Rank-one Weyl strings at irrational complex levels -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Complex
theorem orderOf_exp_parameter_sq {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r:ℂ)) {m : ℕ} (hm : m ≠ 0) :
    orderOf (Complex.exp ((Real.pi:ℂ) * I / (m * κ)) ^ 2) = 0 := by
  let q := Complex.exp ((Real.pi:ℂ) * I / (m * κ))
  have zero : κ ≠ 0 := by simpa using irr 0
  by_contra hn
  let n := orderOf (q^2)
  have np : 0 < n := Nat.pos_of_ne_zero hn
  have eq := pow_orderOf_eq_one (q^2)
  change (q^2)^n = 1 at eq
  dsimp [q] at eq
  rw [← pow_mul, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at eq
  obtain ⟨z,hz⟩ := eq
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmn : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  have hnn : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
  have hnz : (n:ℂ) = z * m * κ := by
    push_cast at hz
    field_simp [zero, hmn] at hz
    linear_combination hz
  have zz : (z:ℂ) ≠ 0 := fun h ↦ hnn (by simpa [h] using hnz)
  apply irr ((n:ℚ) / (z*m))
  push_cast
  apply (eq_div_iff (mul_ne_zero zz hmn)).mpr
  rw [hnz]
  ring
noncomputable def genericParameter (m : ℕ) (κ : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp ((Real.pi:ℂ) * I / (m*κ))) (Complex.exp_ne_zero _)
theorem irrational_weylString_simple {κ : ℂ} (irr : ∀ r : ℚ, κ ≠ (r:ℂ)) {m : ℕ} (hm : m ≠ 0)
    (n : ℕ) (W : Submodule ℂ (Fin (n+1) → ℂ))
    (stableE : ∀ v ∈ W, weylRaise (genericParameter m κ) n v ∈ W)
    (stableF : ∀ v ∈ W, weylLower (genericParameter m κ) n v ∈ W)
    (stableK : ∀ v ∈ W, (fun i ↦ weylStringWeight (genericParameter m κ) n i * v i) ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let q := genericParameter m κ
  have inf : orderOf ((q:ℂ)^2) = 0 := orderOf_exp_parameter_sq irr hm
  have neq : (q:ℂ) ≠ (q:ℂ)⁻¹ := by
    intro h
    have hh : (q:ℂ)^2 = 1 := by calc
      _ = (q:ℂ) * (q:ℂ)⁻¹ := by rw [pow_two, ← h]
      _ = 1 := mul_inv_cancel₀ q.ne_zero
    simp [hh] at inf
  exact weylString_invariantSubspaces q neq n (Or.inl inf) W stableE stableF stableK
end CatLib.SlTwo

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:39:41 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.RowOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The codegree bounds the support of an integral-codegree row

Apply the arithmetic and geometric mean inequality in each nonzero
column of the orbit. Equality forces every supported entry of every
conjugate row to have absolute value one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
open Finset

private theorem amgm {J : Type*} (s : Finset J) (f : J → ℝ)
    (pos : ∀ j ∈ s, 0 < f j) (one : 1 ≤ ∏ j ∈ s, f j) :
    (s.card : ℝ) ≤ ∑ j ∈ s, f j ∧
    ((s.card : ℝ) = ∑ j ∈ s, f j → ∀ j ∈ s, f j = 1) := by
  have lo := Real.log_nonneg one
  rw [Real.log_prod (fun j hj => (pos j hj).ne')] at lo
  have le (j) (hj : j ∈ s) : Real.log (f j) ≤ f j - 1 :=
    Real.log_le_sub_one_of_pos (pos j hj)
  have hi := sum_le_sum le
  have diff : ∑ j ∈ s, (f j - 1) = ∑ j ∈ s, f j - s.card := by
    simp [sum_sub_distrib]
  refine ⟨by linarith,?_⟩
  intro h j hj
  by_contra ne
  have eq := (sum_eq_sum_iff_of_le le).mp (by linarith) j hj
  exact (Real.log_lt_sub_one_of_pos (pos j hj) ne).ne eq

private theorem column_estimate {χ : R} {i : I} (hi : i ∈ rowSupport χ) :
    let f := fun ψ : R => Complex.normSq (ψ (GrothendieckRing.of i.rep))
    ((rowOrbit χ).card : ℝ) ≤ ∑ ψ ∈ rowOrbit χ, f ψ ∧
    (((rowOrbit χ).card : ℝ) = ∑ ψ ∈ rowOrbit χ, f ψ → ∀ ψ ∈ rowOrbit χ, f ψ = 1) := by
  obtain ⟨a,na,e⟩ := orbit_product hi
  apply amgm
  · intro ψ hψ
    exact Complex.normSq_pos.mpr ((mem_rowSupport _ _).mp ((rowSupport_eq hψ).symm ▸ hi))
  · rw [← map_prod,← e,Complex.normSq_intCast]
    exact_mod_cast (show 1 ≤ a * a by rcases (show a ≤ -1 ∨ 1 ≤ a by omega) with h|h <;> nlinarith)

private theorem sum_columns (χ : R) {n : ℕ} (hn : dualCodegree χ = n) :
    (∑ i ∈ rowSupport χ, ∑ ψ ∈ rowOrbit χ,
      Complex.normSq (ψ (GrothendieckRing.of i.rep))) = (rowOrbit χ).card * (n : ℝ) := by
  rw [sum_comm]
  have total (ψ : R) (h : ψ ∈ rowOrbit χ) :
      ∑ i ∈ rowSupport χ, Complex.normSq (ψ (GrothendieckRing.of i.rep)) = (n : ℝ) := by
    rw [← rowSupport_eq h,sum_rowSupport,codegree_eq_of_mem_orbit h hn]
    simp
  rw [sum_congr rfl total,sum_const,nsmul_eq_mul]

/-- An integer formal codegree bounds the number of nonzero character values. -/
theorem card_support_le_codegree (χ : R) {n : ℕ} (hn : dualCodegree χ = n) :
    (rowSupport χ).card ≤ n := by
  have le := sum_le_sum (s := rowSupport χ) (fun i h => (column_estimate h).1)
  rw [sum_columns χ hn,sum_const,nsmul_eq_mul,mul_comm] at le
  have pos : 0 < ((rowOrbit χ).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨χ,self_mem_rowOrbit χ⟩
  exact_mod_cast (le_of_mul_le_mul_left le pos)

/-- In the case of equality every supported value has norm one. -/
theorem normSq_eq_one_of_card (χ : R) {n : ℕ} (hn : dualCodegree χ = n)
    (size : (rowSupport χ).card = n) (i : I) (hi : i ∈ rowSupport χ) :
    Complex.normSq (χ (GrothendieckRing.of i.rep)) = 1 := by
  have agree := (sum_eq_sum_iff_of_le (s := rowSupport χ)
    (fun j h => (column_estimate h).1)).mp
    (by rw [sum_columns χ hn,sum_const,nsmul_eq_mul,size,mul_comm])
  exact (column_estimate hi).2 (agree i hi) χ (self_mem_rowOrbit χ)

end CatLib.Codegree

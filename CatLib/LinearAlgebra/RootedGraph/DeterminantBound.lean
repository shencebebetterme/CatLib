/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:06:00 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.TailDeterminant

/-! # Uniform bounds and integrality of graph determinants -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
theorem characteristic_map (σ : Aut) (x : ℂ) :
    σ (G.characteristic x) = G.characteristic (σ x) := by
  have fix (i j : G.V) : σ (G.adj i j : ℂ) = G.adj i j := by
    obtain ⟨n,e⟩ := G.nat i j
    simp [e]
  simp [characteristic,det_apply',map_sum,map_prod,Matrix.one_apply,fix,apply_ite σ]

theorem characteristic_integral {x : ℂ} (h : IsIntegral ℤ x) :
    IsIntegral ℤ (G.characteristic x) := by
  rw [characteristic,det_apply']
  apply IsIntegral.sum
  intro σ _
  apply IsIntegral.mul (isIntegral_intCast _)
  apply IsIntegral.prod
  intro i _
  obtain ⟨n,e⟩ := G.nat (σ i) i
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.map_apply,e,
    Complex.ofReal_natCast]
  apply IsIntegral.sub _ (isIntegral_natCast _)
  split
  · simpa using h
  rw [mul_zero]
  exact isIntegral_zero

/-- A direct bound from the permutation expansion. -/
theorem characteristic_bound {x : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B)
    (rows : ∀ i, ∑ j, G.adj i j ≤ B) :
    ‖G.characteristic x‖ ≤ (Fintype.card G.V).factorial * (2*B)^Fintype.card G.V := by
  let A := x • (1 : Matrix G.V G.V ℂ) - G.adj.map Complex.ofReal
  have entry (i j : G.V) : ‖A i j‖ ≤ 2*B := by
    have a := (single_le_sum (f := G.adj i) (fun k _ => G.nn i k) (mem_univ j)).trans (rows i)
    simp only [A,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.map_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (G.nn i j)]
    split <;> simp only [mul_one,mul_zero,norm_zero] <;> linarith [norm_nonneg x]
  change ‖A.det‖ ≤ _
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (2*B)^Fintype.card G.V) ?_).trans ?_)
  · intro σ _
    rw [norm_mul,Complex.norm_intCast,norm_prod]
    have one : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [one,one_mul]
    simpa using prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg (A (σ i) i))
      (fun i _ => entry (σ i) i)
  simp [Fintype.card_perm]

def detCap (s B : ℕ) : ℕ := (s+1).factorial * (2*B)^(s+1)

theorem detCap_bound {x : ℂ} {B s : ℕ} (one : 1 ≤ B) (hx : ‖x‖ ≤ (B:ℝ))
    (rows : ∀ i, ∑ j, G.adj i j ≤ B) (size : Fintype.card G.V ≤ s+1) :
    ‖G.characteristic x‖ ≤ detCap s B := by
  refine (G.characteristic_bound hx rows).trans ?_
  unfold detCap
  exact_mod_cast Nat.mul_le_mul (Nat.factorial_le size) (Nat.pow_le_pow_right (by omega) size)
end CatLib.RootedGraph

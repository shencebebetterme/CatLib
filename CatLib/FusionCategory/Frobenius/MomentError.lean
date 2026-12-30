/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:28:54 +08:00
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic

/-! # Recovering a weight from asymptotic moments

A finite sum of exponentials which is little-o of Rⁿ has zero total
coefficient at each node of modulus at least R. Shift the moments to
test a polynomial and interpolate the selector of one node. No
rationality is required of the error term.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Polynomial Filter Topology
open scoped Classical

namespace SpectralTest

variable {R : ℝ} {T : (ℂ → ℂ) →ₗ[ℂ] ℂ}

private theorem shifted (hr : 0 < R)
    (h : Tendsto (fun n : ℕ => T (fun z => z ^ n) / (R : ℂ) ^ n) atTop (𝓝 0))
    (p : ℂ[X]) :
    Tendsto (fun n : ℕ => T (fun z => z ^ n * p.eval z) / (R : ℂ) ^ n) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e (n : ℕ) : (fun z => z ^ n * (p+q).eval z) =
        (fun z => z ^ n * p.eval z) + (fun z => z ^ n * q.eval z) := by
      funext z; simp [mul_add]
    simp_rw [e,map_add,add_div]
    simpa only [add_zero] using hp.add hq
  | monomial m x =>
    have e (n : ℕ) : (fun z => z ^ n * (monomial m x).eval z) =
        x • (fun z => z ^ (n+m)) := by
      funext z
      rw [eval_monomial,Pi.smul_apply,smul_eq_mul,pow_add]
      ring
    have nz : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have t := (h.comp (tendsto_add_atTop_nat m)).const_mul (x * (R : ℂ) ^ m)
    rw [mul_zero] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,e,map_smul,smul_eq_mul,pow_add]
    field_simp

/-- Test an arbitrary function on the part of a finite spectrum above
the error scale, including equality with that scale. -/
theorem cancel {s : Finset ℂ}
    (support : ∀ {f g : ℂ → ℂ}, Set.EqOn f g (s : Set ℂ) → T f = T g)
    (hr : 0 < R)
    (h : Tendsto (fun n : ℕ => T (fun z => z ^ n) / (R : ℂ) ^ n) atTop (𝓝 0))
    (f : ℂ → ℂ) (small : ∀ z, ‖z‖ < R → f z = 0) : T f = 0 := by
  let a (w z : ℂ) := if w = z then f w else 0
  have point (w : ℂ) : T (a w) = 0 := by
    by_cases hw : ‖w‖ < R
    · rw [show a w = 0 from funext fun z => by simp [a,small w hw],map_zero]
    let p := Lagrange.interpolate s id (a w)
    have t : Tendsto (fun n : ℕ => w^n * T (a w) / (R : ℂ)^n) atTop (𝓝 0) := by
      apply (shifted hr h p).congr'
      filter_upwards with n
      rw [← smul_eq_mul,← map_smul]
      refine congrArg (· / (R : ℂ)^n) (support ?_)
      intro z hz
      have e : p.eval z = a w z := Lagrange.eval_interpolate_at_node (a w) (Set.injOn_id _) hz
      by_cases eq : w = z
      · subst z; simp only [e,Pi.smul_apply,smul_eq_mul]
      simp [e,show a w z = 0 by simp [a,eq]]
    have le : ‖T (a w)‖ ≤ ‖(0 : ℂ)‖ := by
      apply ge_of_tendsto t.norm
      filter_upwards with n
      rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
        le_div_iff₀ (pow_pos hr _),mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (le_of_not_gt hw) n)
        (norm_nonneg _)
    exact norm_le_zero_iff.mp (le.trans (norm_zero.le))
  have e : T f = T (∑ w ∈ s, a w) := by
    apply support
    intro z hz
    simp only [Finset.sum_apply,a,Finset.sum_ite_eq',ite_eq_left (show z ∈ s from hz)]
  rw [e,map_sum]
  exact Finset.sum_eq_zero fun w _ => point w

end SpectralTest

end CatLib.Frobenius.External.Companion

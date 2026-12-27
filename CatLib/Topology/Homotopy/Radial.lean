/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1163–1164.
-/
module

public import CatLib.Topology.Homotopy.OpenBox
public import CatLib.Topology.HigherHomotopy
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Radial coordinates on a finite cube -/

namespace Cube.Relative

open Topology Topology.Homotopy unitInterval

noncomputable section

/-- Clamping a number at least one gives one. -/
theorem clamp_of_one_le {s : ℝ} (h : 1 ≤ s) : clamp s = 1 :=
  Set.projIcc_of_right_le zero_le_one h

/-- The reflection of the unit interval commutes with clamping. -/
theorem symm_clamp (s : ℝ) : σ (clamp s) = clamp (1 - s) := by
  apply Subtype.ext
  rw [coe_symm_eq]
  simp only [clamp, ContinuousMap.coe_mk, Set.coe_projIcc, max_def, min_def]
  split_ifs <;> linarith

open CatLib.Cube

/-- The boundary is exactly the level set of radius one. -/
theorem mem_boundary_iff {N : Type*} [Fintype N] (c : N → I) :
    c ∈ Cube.boundary N ↔ rad c = 1 := by
  refine ⟨rad_eq_one_of_mem_boundary, fun h => ?_⟩
  rw [← scale_zero c]
  exact scale_mem_boundary le_rfl (by rw [h]; norm_num)

variable {n : ℕ}

/-- Rescaling a cube so the inner cube of radius `a` occupies the whole cube. -/
def scl (a : ℝ) (c : I^(Fin n)) : I^(Fin n) := scale (a⁻¹ - 1) c

theorem scl_apply (a : ℝ) (c : I^(Fin n)) (i : Fin n) :
    scl a c i = clamp (((c i : ℝ) - 1 / 2) / a + 1 / 2) := by
  apply congrArg clamp
  ring

/-- `scl` is continuous in the factor and the point, where the factor is nonzero. -/
theorem continuous_scl {Z : Type*} [TopologicalSpace Z] {a : Z → ℝ} {c : Z → I^(Fin n)}
    (ha : Continuous a) (ha0 : ∀ z, a z ≠ 0) (hc : Continuous c) :
    Continuous fun z => scl (a z) (c z) :=
  continuous_scale.comp (((ha.inv₀ ha0).sub continuous_const).prodMk hc)

/-- On the inner cube `rad ≤ a`, the clamp in `scl a` does nothing. -/
theorem coe_scl {a : ℝ} (ha : 0 < a) {c : I^(Fin n)} (hc : rad c ≤ a) (i : Fin n) :
    (scl a c i : ℝ) = ((c i : ℝ) - 1 / 2) / a + 1 / 2 := by
  have h := (abs_le.mp ((abs_centred_le_norm c i).trans hc))
  unfold centred at h
  rw [scl_apply]
  apply coe_clamp_of_mem
  · have : -(1 / 2) ≤ ((c i : ℝ) - 1 / 2) / a := by
      rw [le_div_iff₀ ha]; linarith
    linarith
  · have : ((c i : ℝ) - 1 / 2) / a ≤ 1 / 2 := by
      rw [div_le_iff₀ ha]; linarith
    linarith

/-- `scl a` multiplies `rad` by `1 / a` on the inner cube `rad ≤ a`. -/
theorem rad_scl {a : ℝ} (ha : 0 < a) {c : I^(Fin n)} (hc : rad c ≤ a) :
    rad (scl a c) = rad c / a := by
  have e : (fun i => 2 * (scl a c i : ℝ) - 1) = a⁻¹ • (fun i => 2 * (c i : ℝ) - 1) := by
    funext i
    rw [coe_scl ha hc i, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  unfold rad
  rw [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_eq_div]

/-- Two scalings compose, on the inner cube of the first. -/
theorem scl_scl {a b : ℝ} (ha : 0 < a) {c : I^(Fin n)} (hc : rad c ≤ a) :
    scl b (scl a c) = scl (a * b) c := by
  funext i
  rw [scl_apply, scl_apply (a * b), coe_scl ha hc i, add_sub_cancel_right, div_div]

/-- Scaling by one is the identity. -/
theorem scl_one (c : I^(Fin n)) : scl 1 c = c := by
  rw [scl, inv_one, sub_self, scale_zero]

end

end Cube.Relative

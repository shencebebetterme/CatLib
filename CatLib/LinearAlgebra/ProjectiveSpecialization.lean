/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.PrimitiveQuarter
public import CatLib.LinearAlgebra.ProjectiveTrace
public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Infinite projective order by specialization near i
-/

@[expose] public section
noncomputable section
open Filter Topology Polynomial CatLib

/-- A unit whose underlying number is i. -/
def Complex.unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- An open condition at i holds for a primitive root of every sufficiently
large order. -/
theorem Complex.eventually_exists_primitive_unit {S : Set ℂˣ} (ho : IsOpen S)
    (hi : Complex.unitI ∈ S) :
    ∀ᶠ p : ℕ in atTop, ∃ z ∈ S, IsPrimitiveRoot (z : ℂ) p := by
  obtain ⟨V,hV,e⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.mp ho
  have him : Complex.I ∈ V := show Complex.unitI ∈ Units.val ⁻¹' V by rwa [e]
  filter_upwards [Complex.eventually_exists_isPrimitiveRoot_mem (hV.mem_nhds him),
    eventually_gt_atTop 0] with p hp hpos
  obtain ⟨z,hz,hr⟩ := hp
  exact ⟨Units.mk0 z (hr.ne_zero hpos.ne'), by rw [← e]; exact hz, hr⟩

namespace Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the trace at i violates the finite order bound, every specialization
at a primitive root of sufficiently large order has infinite projective
order. The family can have arbitrary finite dimension. -/
theorem eventually_pow_ne_scalar (F : ℂˣ → Matrix ι ι ℂ) (hc : Continuous F)
    (hu : ∀ x, (F x).det ≠ 0)
    (he : ∀ x y : ℂˣ, ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = y → F y = (F x).map σ)
    (hi : (Fintype.card ι : ℝ) ^ Fintype.card ι * ‖(F Complex.unitI).det‖ <
      ‖(F Complex.unitI).trace‖ ^ Fintype.card ι) :
    ∀ᶠ p : ℕ in atTop, ∀ x : ℂˣ, IsPrimitiveRoot (x : ℂ) p →
      ∀ m : ℕ, 0 < m → ∀ c : ℂ, F x ^ m ≠ c • 1 := by
  let d := Fintype.card ι
  let S := {x | (d : ℝ)^d * ‖(F x).det‖ < ‖(F x).trace‖ ^ d}
  have ho : IsOpen S :=
    isOpen_lt (continuous_const.mul hc.matrix_det.norm) (hc.matrix_trace.norm.pow d)
  filter_upwards [Complex.eventually_exists_primitive_unit ho hi, eventually_gt_atTop 0]
    with p h ppos
  obtain ⟨y,hy,hry⟩ := h
  intro x hx m hm c hpow
  obtain ⟨σ,hσ⟩ := exists_complex_lift_of_minpoly_root (hx.isIntegral ppos)
    (show aeval (y:ℂ) (minpoly ℤ (x:ℂ)) = 0 by
      rw [← cyclotomic_eq_minpoly hx ppos, cyclotomic_eq_minpoly hry ppos]
      exact minpoly.aeval ..)
  have b := norm_trace_pow_le_of_scalar_pow (F x) (hu x) hm hpow σ
  have et : σ (F x).trace = (F y).trace := by
    simp [he x y σ hσ,Matrix.trace,map_sum]
  have ed : σ (F x).det = (F y).det := by
    rw [he x y σ hσ]
    exact σ.toRingEquiv.toRingHom.map_det (F x)
  rw [et,ed] at b
  exact (not_lt.mpr b) hy

end Matrix

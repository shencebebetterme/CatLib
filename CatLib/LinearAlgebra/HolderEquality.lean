/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:06:31 +08:00
-/
module

public import CatLib.LinearAlgebra.HolderDensity
public import CatLib.LinearAlgebra.HolderTrace
public import CatLib.LinearAlgebra.SpectralLevel

/-! # Equality in Hölder's inequality for finite-dimensional tracial algebras

Liu–Palcoux–Wu, Proposition 4.1, in the setting used by fusion
bialgebras. For reciprocal exponents `a, 1-a` in the interior, equality
identifies the normalized powers of `|x|` and `|y⁎|`. At `a = 0` the
range of `y` must lie in the maximal singular space of `x`. The latter
condition characterizes equality. The inequality printed in part (2)
also holds for nonzero orthogonal projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open WeightedLp
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]
  {x y : A} {a : ℝ}
local notation "s" => ht.schatten
attribute [local irreducible] schatten

theorem holder_one_eq_iff (ha : a ∈ Set.Ioo (0 : ℝ) 1) (nx : x ≠ 0) (ny : y ≠ 0) :
    s 1 (x*y) = s a x * s (1-a) y ↔
      ht.normDensity a x = ht.normDensity (1-a) (star y) := by
  have h := ht.trace_density_iff ha.1 (sub_pos.mpr ha.2) (add_sub_cancel _ _) nx
    (star_ne_zero.mpr ny)
  have l : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
  rw [ht.schatten_star (compl_mem l)] at h
  exact (ht.holder_trace_iff l x y).trans h

theorem holder_one_cases (ha : a ∈ Set.Ioo (0 : ℝ) 1) (x y : A) :
    s 1 (x*y) = s a x * s (1-a) y ↔
      x = 0 ∨ y = 0 ∨ ht.normDensity a x = ht.normDensity (1-a) (star y) := by
  have l : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
  by_cases nx : x = 0
  · simp [nx,ht.schatten_zero (a := 1) (by simp),ht.schatten_zero l]
  by_cases ny : y = 0
  · simp [ny,ht.schatten_zero (a := 1) (by simp),ht.schatten_zero (compl_mem l)]
  simp only [nx,ny,false_or,ht.holder_one_eq_iff ha nx ny]

theorem op_mul_one_eq_iff (x y : A) :
    s 1 (x*y) = s 0 x * s 1 y ↔ ht.topProjection x * ht.rangeProj y = ht.rangeProj y := by
  have h := ht.holder_trace_iff (a := 0) (by simp) x y
  rw [sub_zero] at h
  exact h.trans (ht.trace_top_iff x y)

theorem one_mul_op_eq_iff (x y : A) :
    s 1 (x*y) = s 1 x * s 0 y ↔
      ht.topProjection (star y) * ht.rangeProj (star x) = ht.rangeProj (star x) := by
  have h := ht.op_mul_one_eq_iff (star y) (star x)
  rwa [← star_mul,ht.schatten_star (by simp),ht.schatten_star (by simp),
    ht.schatten_star (by simp),mul_comm (s 0 y)] at h

/-- Strictness and failure of top-space containment for any nonzero orthogonal pair. -/
theorem holder_endpoint_strict (nx : x ≠ 0) (ny : y ≠ 0) (e : x*y = 0) :
    s 1 (x*y) < s 0 x * s 1 y ∧ ht.topProjection x * ht.rangeProj y ≠ ht.rangeProj y := by
  have h : s 1 (x*y) < s 0 x * s 1 y := by
    rw [e,ht.schatten_zero (by simp)]
    exact mul_pos (ht.schatten_pos _ nx) (ht.schatten_pos _ ny)
  exact ⟨h,mt (ht.op_mul_one_eq_iff x y).mpr h.ne⟩

end CatLib.IsPositiveTrace

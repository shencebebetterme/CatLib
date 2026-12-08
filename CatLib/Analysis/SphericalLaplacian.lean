module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Module.Normalize

/-! # The rotation example from the introduction -/

@[expose] public section

namespace CatLib

open Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extend a complex-valued function `f` on the unit sphere along positive rays.
The value at the origin is set to zero. -/
noncomputable def radialExtension (f : sphere (0 : E) 1 → ℂ) (x : E) : ℂ := by
  classical
  exact if hx : x = 0 then 0 else
    f ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩

/-- Multiplying `x` by a positive scalar `r` preserves the extended value of `f`. -/
theorem radialExtension_smul (f : sphere (0 : E) 1 → ℂ) {r : ℝ} (hr : 0 < r) (x : E) :
    radialExtension f (r • x) = radialExtension f x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [radialExtension, hx, hr.ne', NormedSpace.normalize_smul_of_pos hr]

/-- Take the Euclidean Laplacian of the radial extension of `f` and restrict it
to the unit sphere. Kirillov uses this on smooth functions on the sphere in ℝ³. -/
noncomputable def sphericalLaplacian [FiniteDimensional ℝ E]
    (f : sphere (0 : E) 1 → ℂ) (x : sphere (0 : E) 1) : ℂ :=
  Laplacian.laplacian (radialExtension f) (x : E)

/-- The spherical Laplacian kills the constant function of value `c`. At each
unit vector `x` the radial extension is constant on a neighborhood of `x`. -/
theorem sphericalLaplacian_const [FiniteDimensional ℝ E] (c : ℂ) (x : sphere (0 : E) 1) :
    sphericalLaplacian (fun _ ↦ c) x = 0 := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_sphere (by norm_num) x
  have heq : radialExtension (fun _ : sphere (0 : E) 1 ↦ c) =ᶠ[𝓝 (x : E)] fun _ ↦ c := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [radialExtension, hy]
  simpa [sphericalLaplacian] using (InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds

end CatLib

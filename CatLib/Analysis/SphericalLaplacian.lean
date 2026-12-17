/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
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

/-- Orthogonal changes of variables preserve the Euclidean Laplacian:
`Δ (f ∘ u) x = Δ f (u x)`. Compute the traces in two orthonormal bases related by `u`. -/
theorem laplacian_comp_linearIsometryEquiv [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E ≃ₗᵢ[ℝ] E) (f : E → F) (x : E) :
    Laplacian.laplacian (f ∘ u) x = Laplacian.laplacian f (u x) := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ u) b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map u)]
  dsimp only
  have h := u.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f
    (s := Set.univ) uniqueDiffOn_univ (x := x) (Set.mem_univ _) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  rw [show (f ∘ u) = f ∘ u.toContinuousLinearEquiv from rfl, h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 f (u x))
  funext j
  fin_cases j <;> rfl

/-- Pullback by an orthogonal map intertwines the spherical Laplacian. The map on
the sphere is the restriction of `u`. This gives Kirillov, Lemma 4.62, for rotations of `ℝ³`. -/
theorem sphericalLaplacian_comp_linearIsometryEquiv [FiniteDimensional ℝ E]
    (u : E ≃ₗᵢ[ℝ] E) (f : sphere (0 : E) 1 → ℂ) (x : sphere (0 : E) 1) :
    let U := fun y : sphere (0 : E) 1 ↦
      (⟨u y, mem_sphere_zero_iff_norm.mpr (by simp)⟩ :
        sphere (0 : E) 1)
    sphericalLaplacian (f ∘ U) x = sphericalLaplacian f (U x) := by
  dsimp only [sphericalLaplacian]
  rw [← laplacian_comp_linearIsometryEquiv u (radialExtension f) x]
  apply congrArg (fun F : E → ℂ ↦ Laplacian.laplacian F (x : E))
  funext y
  by_cases hy : y = 0
  · simp [hy, radialExtension]
  · have huy : u y ≠ 0 := fun h ↦ hy (u.injective (by simpa using h))
    simp [radialExtension, hy, huy, NormedSpace.normalize]

end CatLib

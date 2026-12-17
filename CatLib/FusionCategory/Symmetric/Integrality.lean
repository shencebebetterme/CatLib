/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:36:36 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.IntegerSpherical
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Dimension.SphericalPerronField

/-!
# From integer categorical dimensions to integral fusion categories

The field of spherical dimensions contains `FPdim(C)`. Thus rationality
of those dimensions already implies weak integrality. Each simple then
satisfies `|dim X| = FPdim X`, so its FP dimension is an integer.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, Exercise 9.6.2
and Corollary 9.9.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Rationality of `FPdim(C)` is equivalent to weak integrality in every rank. -/
theorem rational_globalFPDim_iff :
    (∃ q : ℚ, fusionGlobalFPDim (C := C) ℂ = q) ↔ IsWeaklyIntegralFusion (C := C) ℂ := by
  constructor
  · rintro ⟨q, eq⟩
    let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
    let := Fintype.ofFinite (SimpleClass C)
    have int := globalFPDim_integral C
    rw [eq] at int
    have qi : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℝ)).mp (by simpa using int)
    obtain ⟨n, en⟩ := IsIntegrallyClosed.isIntegral_iff.mp qi
    exact ⟨n, by rw [eq, ← en]; simp⟩
  · rintro ⟨n, h⟩
    exact ⟨n, by simp [h]⟩

/-- If all the simple spherical dimensions lie in `ℚ`, the category is weakly integral. -/
theorem weaklyIntegral_of_rational_spherical (p : PivotalStructure C) (hs : p.IsSpherical)
    (h : ∀ i : SimpleClass C, ∃ q : ℚ, pivotalDimension ℂ p i.rep = q) :
    IsWeaklyIntegralFusion (C := C) ℂ := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  let K := (algebraMap ℚ ℂ).fieldRange
  have mem (i : SimpleClass C) : pivotalDimension ℂ p i.rep ∈ K := by
    obtain ⟨q, hq⟩ := h i
    exact ⟨q, by simp [hq]⟩
  obtain ⟨q, hq⟩ := globalFPDim_mem_sphericalDimensionField p hs K mem
  apply rational_globalFPDim_iff.mp
  exact ⟨q, Complex.ofReal_injective (by simpa using hq.symm)⟩

/-- Integral simple dimensions for any spherical pivot imply integrality of
the FP dimension on every object, including mixed sums of both signs. -/
theorem integral_of_integer_spherical (p : PivotalStructure C) (hs : p.IsSpherical)
    (h : ∀ i : SimpleClass C, ∃ z : ℤ, pivotalDimension ℂ p i.rep = z) :
    IsIntegralFusion (C := C) ℂ :=
  integral_of_integer_spherical_over ℂ p hs h

variable [SymmetricCategory C]

/-- Every symmetric complex fusion category is integral. The proof uses
only the braiding, with no fiber functor or positivity hypothesis. -/
theorem integral_of_symmetric : IsIntegralFusion (C := C) ℂ :=
  integral_of_symmetric_over ℂ

/-- For a simple `X`, the canonical symmetric dimension is `±FPdim(X)`. -/
theorem norm_symmetricDimension_rep (i : SimpleClass C) :
    ‖symmetricDimension ℂ i.rep‖ = fusionFPDim ℂ i.rep := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  exact norm_pivotalDimension_eq_of_weaklyIntegral _ (symmetricRibbon C).isSpherical
    integral_of_symmetric.isWeaklyIntegral i

end CatLib

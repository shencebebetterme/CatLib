/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:55:07 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.DimensionComparison
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # The strict Perron alternative on the signed dimension character -/

@[expose] public section
namespace CatLib.SelfDualSphericalization
open CategoryTheory
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The strict inequalities in (3.1), independently of the choice of a
Galois embedding maximizing the dimension. -/
def StrictPerronBounds (sd : SelfDualSimples C) : Prop :=
  ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ (signedSquaredDimension sd)).re < fusionGlobalFPDim (C := C) ℂ

/-- Reality, positivity, and the Perron bound for the signed dimension
at all embeddings, including those of an already spherical category. -/
theorem signed_dimension_perron_bound (sd : SelfDualSimples C) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (σ (signedSquaredDimension sd)).im = 0 ∧ 0 < (σ (signedSquaredDimension sd)).re ∧
      (σ (signedSquaredDimension sd)).re ≤ fusionGlobalFPDim (C := C) ℂ := by
  let s := FusionCenter.simpleDoubleDualIso (C := C) ℂ
  rw [signedSquaredDimension_eq sd s]
  obtain ⟨h, hp, hb⟩ := IntrinsicSphericalization.conjugate_intrinsicDimension_bounds s σ
  exact ⟨(congrArg Complex.im h).symm, hp, hb⟩

/-- The strict branch is exactly the absence of a conjugate attaining the
Frobenius–Perron dimension. -/
theorem strictPerronBounds_iff (sd : SelfDualSimples C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    StrictPerronBounds sd ↔ ¬ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  rw [← signedSquaredDimension_eq sd s]
  constructor
  · rintro strict ⟨σ, h⟩
    exact (strict σ).ne (congrArg Complex.re h)
  · intro h σ
    obtain ⟨real, _, bound⟩ := signed_dimension_perron_bound sd σ
    refine bound.lt_of_ne fun eq => h ⟨σ, ?_⟩
    exact Complex.ext eq real

theorem strictPerronBounds_of_nonspherical (sd : SelfDualSimples C)
    (ns : ¬AdmitsSphericalStructure C) : StrictPerronBounds sd :=
  fun σ => (conjugate_signed_dimension_bounds sd σ ns).2.2

end CatLib.SelfDualSphericalization

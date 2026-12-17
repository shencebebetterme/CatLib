/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:30:24 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionRing.Sphericalization.TensorSearch
public import CatLib.FusionCategory.Sphericalization.IntrinsicField
public import CatLib.FusionCategory.Sphericalization.SignedGauge

/-! # The categorical obstruction from a finite signed-table search

The actual spherical cover contributes one of the enumerated signed
tensors. A sign assignment saturating it gives a spherical structure
on the original category by descent on all tensor channels.
-/

@[expose] public section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory SignedTensorSearch

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : ℕ} (e : Fin r ≃ SimpleClass C)

/-- The intrinsic tensor belongs to every search whose additional
numerical filter is known to hold for the category. -/
theorem signedTensor_mem_candidates (test : Tensor r → Bool) (pass : test (signedTensor e)=true) :
    signedTensor e ∈ candidates (categoryTable ℂ e) test :=
  mem_candidates.mpr ⟨signedTensor_bounds e,signedTensor_assoc e,pass⟩

/-- A single basis sign choice on the computed integer table is enough
to descend the tensor-channel pivot, with no duality restriction on
the simple objects and no assumption on the rank. -/
theorem spherical_of_saturated_tensor (sat : Saturated (categoryTable ℂ e) (signedTensor e)) :
    AdmitsSphericalStructure C := by
  obtain ⟨b,h⟩ := sat
  apply spherical_of_resigned C (b ∘ e.symm)
  intro i j k
  simpa only [SelfDualSphericalization.signInt,Function.comp_apply,signedTensor,categoryTable,
    e.apply_symm_apply] using h (e.symm i) (e.symm j) (e.symm k)

/-- If every admissible signed tensor is gauge-saturated, the category is
spherical. A category accepting the additional filter therefore cannot
be nonspherical when the executable search returns the empty finset. -/
theorem spherical_of_obstructions_empty (test : Tensor r → Bool) (pass : test (signedTensor e)=true)
    (empty : obstructions (categoryTable ℂ e) test=∅) : AdmitsSphericalStructure C :=
  spherical_of_saturated_tensor e ((obstructions_empty_iff _ _).mp empty _ (signedTensor_mem_candidates e test pass))

/-- The actual tensor witnesses nonemptiness whenever there is no
spherical structure. Taking the constantly true test is unconditional. -/
theorem actual_mem_obstructions (test : Tensor r → Bool) (pass : test (signedTensor e)=true)
    (nonsph : ¬AdmitsSphericalStructure C) :
    signedTensor e ∈ obstructions (categoryTable ℂ e) test := by
  apply Finset.mem_filter.mpr
  exact ⟨signedTensor_mem_candidates e test pass,fun h => nonsph (spherical_of_saturated_tensor e h)⟩

end CatLib.IntrinsicSphericalization

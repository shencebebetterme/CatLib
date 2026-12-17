/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:32:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColorSpectrum

/-! # Homogeneous preimages for equivariant maps -/

public section
namespace CatLib.Frobenius.ColoredBraid.Dilation

variable {I M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (T : I → Module.End ℂ M) (U : I → Module.End ℂ N)

/-- An equivariant linear map commutes with projection onto any content. -/
theorem map_project (hT : Spans T) (hU : Spans U) (f : M →ₗ[ℂ] N)
    (hf : ∀ i x, f (T i x) = U i (f x)) (c : I → ℕ) (x : M) :
    f (project T hT c x) = project U hU c (f x) := by
  classical
  obtain ⟨s,hs⟩ := sum_project T hT x
  rw [← hs, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hd := project_mem T hT d x
  have hu := map_mem T U f hf hd
  by_cases e : c = d
  · subst d
    rw [project_fixed T hT hd, project_fixed U hU hu]
  · rw [project_ne T hT e hd, map_zero, project_ne U hU e hu]

/-- Every class in the chosen degree has a preimage of the same degree
as soon as it has a preimage in the whole source. -/
theorem map_space_eq (hT : Spans T) (hU : Spans U) (f : M →ₗ[ℂ] N)
    (hf : ∀ i x, f (T i x) = U i (f x)) (c : I → ℕ) (h : space U c ≤ LinearMap.range f) :
    (space T c).map f = space U c := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact map_mem T U f hf hx
  · intro y hy
    obtain ⟨x,rfl⟩ := h hy
    exact ⟨_,project_mem T hT c x,(map_project T U hT hU f hf c x).trans
      (project_fixed U hU hy)⟩

end CatLib.Frobenius.ColoredBraid.Dilation

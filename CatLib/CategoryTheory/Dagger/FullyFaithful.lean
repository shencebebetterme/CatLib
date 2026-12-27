/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:55:44 +08:00
-/
module

public import CatLib.CategoryTheory.CStarSubcategory

/-! # Pulling back adjoints along a fully faithful functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D]

/-- The unique dagger making a given fully faithful functor preserve adjoints. -/
@[instance_reducible] def DaggerCategory.ofFullyFaithful [DaggerCategory D]
    {F : C ⥤ D} (h : F.FullyFaithful) : DaggerCategory C where
  dagger f := h.preimage (dagger (F.map f))
  dagger_id _ := h.map_injective (by simp)
  dagger_comp _ _ := h.map_injective (by simp)
  dagger_dagger _ := h.map_injective (by simp)

/-- For finite-dimensional Hom spaces the same construction pulls back a
complete C*-norm. It keeps the given linear structure on the source. -/
@[instance_reducible] def CStarCategory.ofFullyFaithful [Preadditive C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Preadditive D] [Linear ℂ D] [CStarCategory D]
    {F : C ⥤ D} [F.Additive] [F.Linear ℂ] (h : F.FullyFaithful) : CStarCategory C := by
  let := h.faithful
  let := DaggerCategory.ofFullyFaithful h
  exact CStarCategory.ofFaithful F (fun _ => h.map_preimage _)

end CatLib

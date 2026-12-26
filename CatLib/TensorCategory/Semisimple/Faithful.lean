/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:46:02 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
import CatLib.Models.GradedVec.LineTensor

/-! # Faithful tensor functors reflect the fusion condition -/

public section
namespace CatLib
open CategoryTheory MonoidalCategory
variable {k C D : Type*} [Field k] [Category* C] [Category* D]

/-- Reflection of scalar endomorphisms only needs faithfulness. -/
theorem bijective_algebraMap_end_of_faithful [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] (F : C ⥤ D) [F.Linear k] [F.Faithful] (X : C)
    (h : Function.Bijective (algebraMap k (End (F.obj X)))) :
    Function.Bijective (algebraMap k (End X)) := by
  have scalar (a : k) : F.map (algebraMap k (End X) a).asHom =
      (algebraMap k (End (F.obj X)) a).asHom := by
    change F.map (a • 𝟙 _) = a • 𝟙 _
    rw [F.map_smul, F.map_id]
  constructor
  · intro a b e
    exact h.injective (End.ext ((scalar a).symm.trans (e ▸ scalar b)))
  · intro f
    obtain ⟨a, e⟩ := h.surjective (End.of (F.map f.asHom))
    exact ⟨a, End.ext (F.map_injective ((scalar a).trans (congrArg End.asHom e)))⟩

/-- A multifusion category admitting a faithful linear tensor functor to
a category with scalar unit endomorphisms is fusion. -/
theorem isFusion_of_faithful [MultifusionCategory k C]
    [Preadditive D] [Linear k D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Linear k] [F.Monoidal] [F.Faithful]
    (h : Function.Bijective (algebraMap k (End (𝟙_ D)))) : IsFusionCategory k C :=
  { (inferInstance : IsMultifusionCategory k C) with
    unit_scalars := bijective_algebraMap_end_of_faithful F _
      (bijective_algebraMap_end_of_iso (Functor.Monoidal.εIso F) h) }

end CatLib

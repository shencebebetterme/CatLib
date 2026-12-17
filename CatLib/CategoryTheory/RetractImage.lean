/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:26:43 +08:00
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Retract

/-! # Retracts in the essential image of a fully faithful functor -/

@[expose] public section
namespace CatLib
open CategoryTheory

/-- For a fully faithful `F : C → D` with idempotent complete source, any
retract of `F(X)` is isomorphic to `F(Y)` for a summand `Y` of `X`. -/
theorem mem_essImage_of_retract {C D : Type*} [Category* C] [Category* D]
    [IsIdempotentComplete C] {F : C ⥤ D} (ff : F.FullyFaithful)
    {X : C} {Z : D} (p : Retract Z (F.obj X)) : F.essImage Z := by
  let a := ff.preimage (p.r ≫ p.i)
  have fa : F.map a = p.r ≫ p.i := ff.map_preimage _
  have aa : a ≫ a = a := ff.map_injective (by simp [F.map_comp, fa, Category.assoc])
  obtain ⟨Y,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split X a aa
  have eri : F.map r ≫ F.map i = p.r ≫ p.i := by rw [← F.map_comp, ri, fa]
  have eir : F.map i ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, ir, F.map_id]
  refine ⟨Y, ⟨⟨F.map i ≫ p.r, p.i ≫ F.map r, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc p.r, ← eri]
    simp only [Category.assoc, eir, Category.comp_id]
  · simp [Category.assoc, reassoc_of% eri]

end CatLib

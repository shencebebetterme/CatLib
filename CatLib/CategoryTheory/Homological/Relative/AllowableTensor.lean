/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:09:47 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Allowable maps under a strong monoidal functor
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D}
  {X Y Z : C}
open MonoidalCategory
variable [MonoidalCategory C] [MonoidalCategory D] [U.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace Allowable

omit [MonoidalCategory C] [MonoidalCategory D] [U.Monoidal] in
theorem id (X : C) : Allowable U (𝟙 X) :=
  ⟨𝟙 _, by simp⟩

/-- FGS Lemma 3.1. -/
theorem tensor {X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Allowable U f)
    (hg : Allowable U g) : Allowable U (f ⊗ₘ g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨δ U Y Y' ≫ (a ⊗ₘ b) ≫ μ U X X', ?_⟩
  rw [map_tensor]
  simp only [assoc, μ_δ_assoc]
  rw [tensorHom_comp_tensorHom_assoc (f₁ := a) (f₂ := b), tensorHom_comp_tensorHom_assoc, ha, hb]

theorem left (X : C) {f : Y ⟶ Z} (h : Allowable U f) : Allowable U (X ◁ f) := by
  simpa only [id_tensorHom] using (id X).tensor h

theorem right (X : C) {f : Y ⟶ Z} (h : Allowable U f) : Allowable U (f ▷ X) := by
  simpa only [tensorHom_id] using h.tensor (id X)

theorem split_left (X : C) {f : Y ⟶ Z} [IsSplitEpi (U.map f)] :
    IsSplitEpi (U.map (X ◁ f)) := by
  rw [map_whiskerLeft]
  refine IsSplitEpi.mk' ⟨δ U X Z ≫ (U.obj X ◁ section_ (U.map f)) ≫ μ U X Y, ?_⟩
  simp only [assoc, μ_δ_assoc, ← whiskerLeft_comp_assoc, IsSplitEpi.id, whiskerLeft_id, id_comp, δ_μ]

theorem split_right (X : C) {f : Y ⟶ Z} [IsSplitEpi (U.map f)] :
    IsSplitEpi (U.map (f ▷ X)) := by
  rw [map_whiskerRight]
  refine IsSplitEpi.mk' ⟨δ U Z X ≫ (section_ (U.map f) ▷ U.obj X) ≫ μ U Y X, ?_⟩
  simp only [assoc, μ_δ_assoc, ← comp_whiskerRight_assoc, IsSplitEpi.id, id_whiskerRight, id_comp, δ_μ]

end Allowable

end CatLib

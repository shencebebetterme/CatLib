/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:11:20 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.SimpleTensorator
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Coherence of a tensor comparison can be tested on simple objects -/

@[expose] public section
noncomputable section
namespace CatLib.ChannelComparison.Labels
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {k I : Type} [Field k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C]
    [Category.{0} D] [FusionCategory k D]
    {V : I → C} {W : I → D}

variable (v : Labels V) (F : C ⥤ D) [F.Additive]
    (μ : curriedTensorPre F ≅ curriedTensorPost F)
local notation "m" => fun X Y => Iso.app (Iso.app μ X) Y
open Category

include v in
theorem test (G : C ⥤ D) [G.Additive] {X : C} {Y : D} {f g : G.obj X ⟶ Y}
    (h : ∀ i (a : V i ⟶ X), G.map a ≫ f = G.map a ≫ g) : f = g := by
  apply Semisimple.map_ext_simple G (IsMultifusionCategory.semisimple (k := k) X)
  intro x a
  obtain ⟨i,rfl⟩ := v.index.surjective x
  apply (cancel_epi (G.map (v.iso i).hom)).mp
  simpa only [G.map_comp,assoc] using h i ((v.iso i).hom ≫ a)

omit [F.Additive] in
@[reassoc] theorem left_natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((F.map f ⊗ₘ F.map g) ⊗ₘ F.map h) ≫ (m X' Y').hom ▷ F.obj Z' ≫ (m (X' ⊗ Y') Z').hom =
      (m X Y).hom ▷ F.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ F.map ((f ⊗ₘ g) ⊗ₘ h) := by
  rw [← natural,← tensorHom_id,← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,natural,comp_id,id_comp]

omit [F.Additive] in
@[reassoc] theorem right_natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (F.map f ⊗ₘ (F.map g ⊗ₘ F.map h)) ≫ F.obj X' ◁ (m Y' Z').hom ≫ (m X' (Y' ⊗ Z')).hom =
      F.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom ≫ F.map (f ⊗ₘ (g ⊗ₘ h)) := by
  rw [← natural,← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,natural,comp_id,id_comp]

include v in
theorem association (t : ∀ i j l,
    F.obj (V i) ◁ (m (V j) (V l)).hom ≫ (m (V i) (V j ⊗ V l)).hom ≫ F.map (α_ _ _ _).inv =
    (α_ _ _ _).inv ≫ (m (V i) (V j)).hom ▷ F.obj (V l) ≫ (m (V i ⊗ V j) (V l)).hom)
    (X Y Z : C) :
    (m X Y).hom ▷ F.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ F.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom := by
  apply (cancel_epi (α_ _ _ _).inv).mp
  apply (cancel_mono (F.map (α_ X Y Z).inv)).mp
  simp only [assoc,Iso.inv_hom_id_assoc,← F.map_comp,Iso.hom_inv_id,F.map_id]
  erw [comp_id]
  apply v.test (F ⋙ tensorRight (F.obj Y ⊗ F.obj Z))
  intro i f
  apply v.test (F ⋙ tensorRight (F.obj Z) ⋙ tensorLeft (F.obj (V i)))
  intro j g
  apply v.test (F ⋙ tensorLeft (F.obj (V j)) ⋙ tensorLeft (F.obj (V i)))
  intro l h
  change F.obj (V i) ◁ (F.obj (V j) ◁ F.map h) ≫ F.obj (V i) ◁ (F.map g ▷ F.obj Z) ≫
    F.map f ▷ _ ≫ _ = F.obj (V i) ◁ (F.obj (V j) ◁ F.map h) ≫ F.obj (V i) ◁ (F.map g ▷ F.obj Z) ≫
      F.map f ▷ _ ≫ _
  rw [← whiskerLeft_comp_assoc,← tensorHom_def',← tensorHom_def'_assoc,
    ← whiskerLeft_comp_assoc,← tensorHom_def',← tensorHom_def'_assoc,
    associator_inv_naturality_assoc,left_natural,right_natural_assoc,← F.map_comp,
    associator_inv_naturality,F.map_comp]
  simpa only [assoc] using (t i j l =≫ F.map ((f ⊗ₘ g) ⊗ₘ h)).symm

variable [BraidedCategory C] [BraidedCategory D]
open BraidedCategory

include v in
theorem crossing (t : ∀ i j,
    (m (V i) (V j)).hom ≫ F.map (β_ _ _).hom =
      (β_ _ _).hom ≫ (m (V j) (V i)).hom)
    (X Y : C) :
    (m X Y).hom ≫ F.map (β_ X Y).hom = (β_ _ _).hom ≫ (m Y X).hom := by
  apply v.test (F ⋙ tensorRight (F.obj Y))
  intro i f
  apply v.test (F ⋙ tensorLeft (F.obj (V i)))
  intro j g
  change F.obj (V i) ◁ F.map g ≫ F.map f ▷ _ ≫ _ =
    F.obj (V i) ◁ F.map g ≫ F.map f ▷ _ ≫ _
  rw [← tensorHom_def'_assoc,← tensorHom_def'_assoc,← assoc,natural,assoc,← F.map_comp,
    braiding_naturality,F.map_comp,← assoc,t,assoc,braiding_naturality_assoc,natural]

end CatLib.ChannelComparison.Labels

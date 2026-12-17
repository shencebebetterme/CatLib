/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:55:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Boundary

/-! # Conjugation across partially overlapping blocks of wires -/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v w v' w'
variable {I : Type u} {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {D : Type v'} [Category.{w'} D] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
namespace Boundary
variable {a b x y z : Boundary I}

section
variable {A B X Y Z X' Y' Z' : D}

@[reassoc] private theorem forward (f : A ⟶ X ⊗ Y) (g : Y ⊗ Z ⟶ B)
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Y' ⟶ Y) (t : Z' ⟶ Z) (h : v ≫ w = 𝟙 _) :
    (f ≫ (u ⊗ₘ v)) ▷ Z' ≫ (α_ X' Y' Z').hom ≫ X' ◁ ((w ⊗ₘ t) ≫ g) =
      A ◁ t ≫ f ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ g ≫ u ▷ B := by
  simp only [tensorHom_def,comp_whiskerRight,whiskerLeft_comp,Category.assoc]
  rw [associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,← comp_whiskerRight,h,
    id_whiskerRight,whiskerLeft_id,Category.id_comp,associator_naturality_left_assoc,
    whisker_exchange_assoc,associator_naturality_right_assoc,whisker_exchange]
  rw [← whisker_exchange_assoc]

@[reassoc] private theorem backward (f : A ⟶ Y ⊗ Z) (g : X ⊗ Y ⟶ B)
    (u : X' ⟶ X) (v : Y ⟶ Y') (w : Y' ⟶ Y) (t : Z ⟶ Z') (h : v ≫ w = 𝟙 _) :
    X' ◁ (f ≫ (v ⊗ₘ t)) ≫ (α_ X' Y' Z').inv ≫ ((u ⊗ₘ w) ≫ g) ▷ Z' =
      u ▷ A ≫ X ◁ f ≫ (α_ X Y Z).inv ≫ g ▷ Z ≫ B ◁ t := by
  simp only [tensorHom_def',comp_whiskerRight,whiskerLeft_comp,Category.assoc]
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,← whiskerLeft_comp,h,
    whiskerLeft_id,id_whiskerRight,Category.id_comp,associator_inv_naturality_right_assoc,
    ← whisker_exchange_assoc u f,associator_inv_naturality_left_assoc,← whisker_exchange g t]
  rw [whisker_exchange_assoc]

end

theorem chain (f : a.obj c ⟶ y.obj c) (g : y.obj c ⟶ b.obj c) (h : y.Cancels c F) :
    conjugate c F f ≫ conjugate c F g = conjugate c F (f ≫ g) := by
  unfold Cancels at h
  simp only [conjugate,Category.assoc,Functor.map_comp]
  rw [← Category.assoc (y.split c F),h,Category.id_comp]

variable [IsFrobeniusMonoidal F]
attribute [reassoc] IsFrobeniusMonoidal.map_whiskerRight_whiskerLeft
  IsFrobeniusMonoidal.map_whiskerLeft_whiskerRight

theorem forward_overlap (f : a.obj c ⟶ (x ⋆ᵇ y).obj c)
    (g : (y ⋆ᵇ z).obj c ⟶ b.obj c) (h : y.Cancels c F) :
    conjugate c F f ▷ z.obj (F.obj ∘ c) ≫ (α_ _ _ _).hom ≫ x.obj (F.obj ∘ c) ◁ conjugate c F g =
      conjugate c F (a := a ⋆ᵇ z) (b := x ⋆ᵇ b)
        (f ▷ z.obj c ≫ (α_ _ _ _).hom ≫ x.obj c ◁ g) := by
  unfold conjugate
  simp only [split,join,obj]
  rw [← Category.assoc (F.map f), ← Category.assoc _ _ (b.split c F), Category.assoc _ (μ F _ _) (F.map g),
    comp_whiskerRight,whiskerLeft_comp _ _ (b.split c F),Category.assoc,
    forward_assoc _ _ _ _ _ _ h]
  simp only [Category.assoc,IsFrobeniusMonoidal.map_whiskerRight_whiskerLeft_assoc,
    tensorHom_def]


theorem backward_overlap (f : a.obj c ⟶ (y ⋆ᵇ z).obj c)
    (g : (x ⋆ᵇ y).obj c ⟶ b.obj c) (h : y.Cancels c F) :
    x.obj (F.obj ∘ c) ◁ conjugate c F f ≫ (α_ _ _ _).inv ≫ conjugate c F g ▷ z.obj (F.obj ∘ c) =
      conjugate c F (a := x ⋆ᵇ a) (b := b ⋆ᵇ z)
        (x.obj c ◁ f ≫ (α_ _ _ _).inv ≫ g ▷ z.obj c) := by
  unfold conjugate
  simp only [split,join,obj]
  rw [← Category.assoc (F.map f), ← Category.assoc _ _ (b.split c F), Category.assoc _ (μ F _ _) (F.map g),
    whiskerLeft_comp,comp_whiskerRight _ (b.split c F),Category.assoc,
    backward_assoc _ _ _ _ _ _ h]
  simp only [Category.assoc,IsFrobeniusMonoidal.map_whiskerLeft_whiskerRight_assoc,
    tensorHom_def']


end Boundary
end CatLib.StringDiagram

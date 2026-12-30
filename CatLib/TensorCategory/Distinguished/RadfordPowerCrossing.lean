/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:31:36 +08:00
-/
module

public import CatLib.TensorCategory.Classification
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Twisted crossings and their composition

A crossing from F to G carries F(X) through a fixed object D, leaving
G(X) on the other side. Two such crossings compose by tensoring their
fixed objects. The tensorators are explicit so that this also applies to
the two different double-dual functors with their canonical comparisons.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.Radford

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The tensor comparison isomorphisms of a functor. -/
abbrev Tensorator (F : B ⥤ C) := ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)

/-- The tensor comparison for the composite, in the order of functor composition. -/
def composite {F : A ⥤ B} {G : B ⥤ C} (a : Tensorator F) (b : Tensorator G) : Tensorator (F ⋙ G) :=
  fun X Y => b (F.obj X) (F.obj Y) ≪≫ G.mapIso (a X Y)

/-- A tensor-compatible twisted crossing, written before tensoring by the
inverse of D. Neither invertibility of D nor rigidity is needed here. -/
structure Crossing {F G : B ⥤ C} (a : Tensorator F) (b : Tensorator G) (D : C) where
  iso : ∀ X, F.obj X ⊗ D ≅ D ⊗ G.obj X
  natural : ∀ {X Y} (f : X ⟶ Y), F.map f ▷ D ≫ (iso Y).hom = (iso X).hom ≫ D ◁ G.map f
  tensor : ∀ X Y, (a X Y).hom ▷ D ≫ (iso (X ⊗ Y)).hom =
    (α_ _ _ _).hom ≫ F.obj X ◁ (iso Y).hom ≫ (α_ _ _ _).inv ≫
      (iso X).hom ▷ G.obj Y ≫ (α_ _ _ _).hom ≫ D ◁ (b X Y).hom

namespace Crossing

variable {F G H : B ⥤ C} {a : Tensorator F} {b : Tensorator G} {c : Tensorator H}
  {D E : C}

/-- Substitution of a functor in a crossing. -/
def precompose {K : A ⥤ B} (s : Crossing a b D) (m : Tensorator K) :
    Crossing (composite m a) (composite m b) D where
  iso X := s.iso (K.obj X)
  natural f := s.natural (K.map f)
  tensor X Y := by
    dsimp only [composite, Iso.trans_hom, Functor.mapIso_hom, Functor.comp_obj]
    rw [comp_whiskerRight, Category.assoc, s.natural, ← Category.assoc, s.tensor,
      whiskerLeft_comp]
    simp only [Category.assoc]

/-- Replace the fixed object in a crossing by an isomorphic object. -/
def transport (s : Crossing a b D) (e : D ≅ E) : Crossing a b E where
  iso X := whiskerLeftIso (F.obj X) e.symm ≪≫ s.iso X ≪≫ whiskerRightIso e (G.obj X)
  natural {X Y} f := by
    dsimp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [← whisker_exchange_assoc, ← Category.assoc (F.map f ▷ _), s.natural]
    simp only [Category.assoc, whisker_exchange]
  tensor X Y := by
    dsimp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [← whisker_exchange_assoc, ← Category.assoc ((a X Y).hom ▷ D), s.tensor]
    calc
      _ = 𝟙 _ ⊗≫ F.obj X ◁ ((F.obj Y ◁ e.inv ≫ (s.iso Y).hom ≫ e.hom ▷ G.obj Y) ≫
          e.inv ▷ G.obj Y) ⊗≫ ((s.iso X).hom ≫ e.hom ▷ G.obj X) ▷ G.obj Y ⊗≫
            E ◁ (b X Y).hom := by
        have h : (F.obj Y ◁ e.inv ≫ (s.iso Y).hom ≫ e.hom ▷ G.obj Y) ≫
            e.inv ▷ G.obj Y = F.obj Y ◁ e.inv ≫ (s.iso Y).hom := by
          simp only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
            id_whiskerRight, Category.comp_id]
        rw [h]
        simp only [Category.assoc, whisker_exchange e.hom]
        monoidal
      _ = _ := by monoidal

/-- Two successive crossings are a single crossing past the tensor product. -/
def comp (s : Crossing a b D) (t : Crossing b c E) : Crossing a c (D ⊗ E) where
  iso X := (α_ _ _ _).symm ≪≫ whiskerRightIso (s.iso X) E ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso D (t.iso X) ≪≫ (α_ _ _ _).symm
  natural {X Y} f := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ (F.map f ▷ D ≫ (s.iso Y).hom) ▷ E ⊗≫ D ◁ (t.iso Y).hom ⊗≫
          𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (s.iso X).hom ▷ E ⊗≫ D ◁ (G.map f ▷ E ≫ (t.iso Y).hom) ⊗≫
          𝟙 _ := by rw [s.natural]; monoidal
      _ = _ := by rw [t.natural]; monoidal
  tensor X Y := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ ((a X Y).hom ▷ D ≫ (s.iso (X ⊗ Y)).hom) ▷ E ⊗≫
          D ◁ (t.iso (X ⊗ Y)).hom ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (F.obj X ◁ (s.iso Y).hom) ▷ E ⊗≫
          ((s.iso X).hom ▷ G.obj Y) ▷ E ⊗≫
          D ◁ ((b X Y).hom ▷ E ≫ (t.iso (X ⊗ Y)).hom) ⊗≫ 𝟙 _ := by
        rw [s.tensor]; monoidal
      _ = 𝟙 _ ⊗≫ (F.obj X ◁ (s.iso Y).hom) ▷ E ⊗≫
          ((s.iso X).hom ▷ (G.obj Y ⊗ E) ≫ (D ⊗ G.obj X) ◁ (t.iso Y).hom) ⊗≫
          D ◁ ((t.iso X).hom ▷ H.obj Y) ⊗≫ (D ⊗ E) ◁ (c X Y).hom := by
        rw [t.tensor]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- A crossing with the unit yields a natural isomorphism. -/
def toIso (s : Crossing a b (𝟙_ C)) : F ≅ G :=
  NatIso.ofComponents (fun X => (ρ_ _).symm ≪≫ s.iso X ≪≫ λ_ _) fun {X Y} f => by
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    rw [rightUnitor_inv_naturality_assoc, ← Category.assoc (F.map f ▷ _),
      s.natural, Category.assoc, leftUnitor_naturality]
    simp only [Category.assoc]

/-- The resulting natural isomorphism preserves the tensorators. -/
theorem toIso_tensor (s : Crossing a b (𝟙_ C)) (X Y : B) :
    (a X Y).hom ≫ s.toIso.hom.app (X ⊗ Y) =
      (s.toIso.hom.app X ⊗ₘ s.toIso.hom.app Y) ≫ (b X Y).hom := by
  dsimp only [toIso, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom]
  rw [rightUnitor_inv_naturality_assoc, ← Category.assoc ((a X Y).hom ▷ _), s.tensor,
    tensorHom_def']
  monoidal

end Crossing
end CatLib.Radford

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:44:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.CategoryTheory.Monoidal.FactorTransport

/-! # Splitting the first coefficient of a translated tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.TensorCoefficient
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
open Functor.Monoidal
set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (J : C ⥤ D) [J.Monoidal] {K : C ⥤ D} [K.Monoidal] {X Y Z : C} {U V W L M N : D}
set_option backward.isDefEq.respectTransparency false

def split (X Y : C) (L : D) : J.obj (X ⊗ Y) ⊗ L ≅ J.obj X ⊗ (J.obj Y ⊗ L) :=
  whiskerRightIso (μIso J X Y).symm L ≪≫ α_ _ _ _

def strip (L : D) : J.obj (𝟙_ C) ⊗ L ≅ L :=
  whiskerRightIso (εIso J).symm L ≪≫ λ_ _

@[reassoc] theorem split_natural (X : C) (f : Y ⟶ Z) (L : D) :
    (split J X Y L).hom ≫ J.obj X ◁ J.map f ▷ L =
      J.map (X ◁ f) ▷ L ≫ (split J X Z L).hom := by
  change (δ J X Y ▷ L ≫ (α_ _ _ _).hom) ≫ _ = _ ≫ δ J X Z ▷ L ≫ (α_ _ _ _).hom
  rw [assoc,← associator_naturality_middle,← comp_whiskerRight_assoc,δ_natural_right,
    comp_whiskerRight,assoc]

@[reassoc] theorem split_left (Y : C) (L : D) :
    (split J (𝟙_ C) Y L).hom ≫ (strip J (J.obj Y ⊗ L)).hom =
      J.map (λ_ Y).hom ▷ L := by
  change (δ J _ Y ▷ L ≫ (α_ _ _ _).hom) ≫ η J ▷ _ ≫ (λ_ _).hom = _
  rw [← left_unitality_hom]
  monoidal

@[reassoc] theorem split_right (X : C) (L : D) :
    (split J X (𝟙_ C) L).hom ≫ J.obj X ◁ (strip J L).hom =
      J.map (ρ_ X).hom ▷ L := by
  change (δ J X _ ▷ L ≫ (α_ _ _ _).hom) ≫ J.obj X ◁ (η J ▷ L ≫ (λ_ _).hom) = _
  rw [← right_unitality_hom]
  monoidal

variable {J}

theorem strip_square {a : J.obj (𝟙_ C) ⟶ K.obj (𝟙_ C)}
    (e : a ≫ η K = η J) (f : U ⟶ V) :
    (a ⊗ₘ f) ≫ (strip K V).hom = (strip J U).hom ≫ f := by
  change _ ≫ η K ▷ V ≫ (λ_ _).hom = (η J ▷ U ≫ (λ_ _).hom) ≫ _
  rw [tensorHom_def',assoc,← comp_whiskerRight_assoc,e,whisker_exchange_assoc,
    leftUnitor_naturality,assoc]

theorem tensor_strip {f : J.obj (𝟙_ C) ⟶ K.obj (𝟙_ C)}
    (e : f ≫ η K = η J) {a : U ⟶ V} {b : J.obj (𝟙_ C) ⊗ U ⟶ K.obj (𝟙_ C) ⊗ V} :
    b ≫ (strip K V).hom = (strip J U).hom ≫ a ↔ b = f ⊗ₘ a := by
  rw [← strip_square e, cancel_mono]

theorem split_tensor {a : J.obj X ⟶ K.obj X} {b : J.obj Y ⟶ K.obj Y}
    {c : J.obj (X ⊗ Y) ⟶ K.obj (X ⊗ Y)} (f : L ⟶ M) [IsIso f]
    [(tensorRight L).Faithful] :
    (c ⊗ₘ f) ≫ (split K X Y M).hom = (split J X Y L).hom ≫ (a ⊗ₘ (b ⊗ₘ f)) ↔
      c ≫ δ K X Y = δ J X Y ≫ (a ⊗ₘ b) := by
  change _ ≫ δ K X Y ▷ M ≫ (α_ _ _ _).hom =
    (δ J X Y ▷ L ≫ (α_ _ _ _).hom) ≫ _ ↔ _
  rw [assoc,← associator_naturality,← assoc,← assoc,← tensorHom_id,← tensorHom_id]
  simp only [tensorHom_comp_tensorHom,id_comp,comp_id,cancel_mono]
  rw [tensorHom_def,tensorHom_def,cancel_mono]
  exact ⟨fun h => (tensorRight L).map_injective h,fun h => by rw [h]⟩

end CatLib.TensorCoefficient

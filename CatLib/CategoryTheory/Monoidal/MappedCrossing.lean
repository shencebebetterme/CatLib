/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:56:04 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Crossings along a tensor functor

Allow the label carried past a test object to change on the way. In
particular these identities apply to both hexagons of a crossed braiding.
-/

@[expose] public section
namespace CategoryTheory.Functor.Monoidal
open MonoidalCategory LaxMonoidal OplaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {M N X Y Z U V : C}

/-- Apply a tensor functor to a morphism between binary tensor products. -/
def mapPair (f : X ⊗ Y ⟶ U ⊗ V) : F.obj X ⊗ F.obj Y ⟶ F.obj U ⊗ F.obj V :=
  μ F X Y ≫ F.map f ≫ δ F U V

theorem mapPair_injective [F.Faithful] :
    Function.Injective (mapPair F (X := X) (Y := Y) (U := U) (V := V)) := by
  intro a b h
  exact F.map_injective ((cancel_mono (δ F U V)).mp ((cancel_epi (μ F X Y)).mp h))

@[reassoc] theorem mapPair_post (f : M ⊗ X ⟶ Y ⊗ N) (a : Y ⟶ Z) :
    mapPair F (f ≫ a ▷ N) = mapPair F f ≫ F.map a ▷ F.obj N := by
  rw [mapPair,mapPair,F.map_comp,Category.assoc,Category.assoc,Category.assoc,δ_natural_left]

@[reassoc] theorem mapPair_pre (f : M ⊗ Y ⟶ Z ⊗ N) (a : X ⟶ Y) :
    mapPair F (M ◁ a ≫ f) = F.obj M ◁ F.map a ≫ mapPair F f := by
  rw [mapPair,mapPair,F.map_comp,μ_natural_right_assoc,Category.assoc]

theorem mapPair_naturality [F.Faithful] (f : M ⊗ X ⟶ Y ⊗ M)
    (g : N ⊗ X ⟶ Y ⊗ N) (a : M ⟶ N) :
    a ▷ X ≫ g = f ≫ Y ◁ a ↔ F.map a ▷ F.obj X ≫ mapPair F g = mapPair F f ≫ F.obj Y ◁ F.map a := by
  rw [← (mapPair_injective F).eq_iff]
  simp only [mapPair,F.map_comp,μ_natural_left_assoc,Category.assoc,δ_natural_right]

set_option maxHeartbeats 700000 in
theorem mapPair_product [F.Faithful] (u : N ⊗ X ⟶ Y ⊗ N) (v : M ⊗ Y ⟶ Z ⊗ M)
    (w : (M ⊗ N) ⊗ X ⟶ Z ⊗ (M ⊗ N)) :
    (M ◁ u ≫ (α_ M Y N).inv ≫ v ▷ N ≫ (α_ Z M N).hom = (α_ M N X).inv ≫ w) ↔
    (F.obj M ◁ mapPair F u ≫ (α_ _ _ _).inv ≫ mapPair F v ▷ F.obj N ≫
        (α_ _ _ _).hom ≫ F.obj Z ◁ μ F M N =
      (α_ _ _ _).inv ≫ μ F M N ▷ F.obj X ≫ mapPair F w) := by
  rw [Iso.eq_inv_comp, Iso.eq_inv_comp, ← (mapPair_injective F).eq_iff,
    ← cancel_epi (μ F M N ▷ F.obj X)]
  simp only [mapPair, F.map_comp, map_associator, map_associator_inv, map_whiskerLeft,
    map_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [μ_δ_assoc, μ_δ, Category.comp_id, whiskerRight_μ_δ_assoc]

set_option maxHeartbeats 700000 in
theorem mapPair_tensor (u : M ⊗ X ⟶ U ⊗ M) (v : M ⊗ Y ⟶ V ⊗ M)
    (w : M ⊗ (X ⊗ Y) ⟶ (U ⊗ V) ⊗ M)
    (h : u ▷ Y ≫ (α_ _ _ _).hom ≫ U ◁ v ≫ (α_ _ _ _).inv = (α_ _ _ _).hom ≫ w) :
    mapPair F u ▷ F.obj Y ≫ (α_ _ _ _).hom ≫ F.obj U ◁ mapPair F v ≫ (α_ _ _ _).inv ≫
        μ F U V ▷ F.obj M =
      (α_ _ _ _).hom ≫ F.obj M ◁ μ F X Y ≫ mapPair F w := by
  rw [← Iso.inv_comp_eq] at h
  rw [← Iso.inv_comp_eq, ← h]
  simp only [mapPair, F.map_comp, map_associator, map_associator_inv, map_whiskerLeft,
    map_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [μ_δ_assoc, μ_δ, Category.comp_id, whiskerLeft_μ_δ_assoc]

end CategoryTheory.Functor.Monoidal

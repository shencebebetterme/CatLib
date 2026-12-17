/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:37:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContextLoss

/-! # Keeping track of the two sides of a tensor cut

The active word sits inside an outer functor F. Its factors on the two
sides of a cut have separate outer functors. Inserting another pair of
objects changes all three functors compatibly, even when the objects
are no longer words.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

structure TensorCut (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] where
  F : C ⥤ C
  L : C ⥤ C
  R : C ⥤ C
  G : C ⥤ C
  adj : G ⊣ F
  add : F.Additive
  iso : ∀ X Y, F.obj (X ⊗ Y) ≅ L.obj X ⊗ R.obj Y
  nat : ∀ {X Y X' Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
    F.map (f ⊗ₘ g) ≫ (iso X' Y').hom = (iso X Y).hom ≫ (L.map f ⊗ₘ R.map g)

attribute [instance] TensorCut.add

namespace TensorCut

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (c : TensorCut C) {A B D E H J X Y X' Y' : C}

def start (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] : TensorCut C where
  F := 𝟭 C
  L := 𝟭 C
  R := 𝟭 C
  G := 𝟭 C
  adj := Adjunction.id
  add := inferInstance
  iso _ _ := Iso.refl _
  nat f g := by simp

def regroup (A B X Y : C) : A ⊗ ((X ⊗ Y) ⊗ B) ≅ (A ⊗ X) ⊗ (Y ⊗ B) :=
  whiskerLeftIso A (α_ X Y B) ≪≫ (α_ A X _).symm

theorem regroup_nat (f : A ⟶ D) (g : B ⟶ E) (u : X ⟶ X') (v : Y ⟶ Y') :
    (f ⊗ₘ ((u ⊗ₘ v) ⊗ₘ g)) ≫ (regroup (k := k) D E X' Y').hom =
      (regroup (k := k) A B X Y).hom ≫ ((f ⊗ₘ u) ⊗ₘ (v ⊗ₘ g)) := by
  simp only [regroup, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, tensorHom_comp_whiskerLeft, associator_naturality,
    ← whiskerLeft_comp_tensorHom, Category.assoc, associator_inv_naturality, Category.assoc]

def surround (A B : C) : TensorCut C where
  F := tensorRight B ⋙ tensorLeft A ⋙ c.F
  L := tensorLeft A ⋙ c.L
  R := tensorRight B ⋙ c.R
  G := c.G ⋙ tensorLeft (Aᘁ : C) ⋙ tensorRight (ᘁB : C)
  adj := c.adj.comp ((tensorLeftAdjunction A (Aᘁ)).comp (tensorRightAdjunction (ᘁB) B))
  add := inferInstance
  iso X Y := c.F.mapIso (regroup (k := k) A B X Y) ≪≫ c.iso (A ⊗ X) (Y ⊗ B)
  nat := by
    intro X Y X' Y' u v
    have h := regroup_nat (k := k) (𝟙 A) (𝟙 B) u v
    rw [tensorHom_id, id_tensorHom, id_tensorHom, tensorHom_id] at h
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom]
    erw [← Category.assoc, ← c.F.map_comp, h, c.F.map_comp, Category.assoc, c.nat, Category.assoc]
    rfl

def sides (f : A ⟶ D) (g : B ⟶ E) : (c.surround A B).F ⟶ (c.surround D E).F where
  app X := c.F.map (f ⊗ₘ (X ◁ g))
  naturality := by
    intro X Y u
    change c.F.map (A ◁ (u ▷ B)) ≫ _ = _ ≫ c.F.map (D ◁ (u ▷ E))
    rw [← c.F.map_comp, ← c.F.map_comp, whiskerLeft_comp_tensorHom,
      tensorHom_comp_whiskerLeft, whisker_exchange]

theorem sides_nat (f : A ⟶ D) (g : B ⟶ E) (X Y : C) :
    (c.sides f g).app (X ⊗ Y) ≫ ((c.surround D E).iso X Y).hom =
      ((c.surround A B).iso X Y).hom ≫ (c.L.map (f ▷ X) ⊗ₘ c.R.map (Y ◁ g)) := by
  have h := regroup_nat (k := k) f g (𝟙 X) (𝟙 Y)
  rw [id_tensorHom_id, id_tensorHom, tensorHom_id, id_tensorHom] at h
  simp only [sides, surround, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← c.F.map_comp, h, c.F.map_comp, Category.assoc, c.nat, Category.assoc]

theorem sides_comp (f : A ⟶ D) (g : B ⟶ E) (a : D ⟶ H) (b : E ⟶ J) (X : C) :
    (c.sides f g).app X ≫ (c.sides a b).app X = (c.sides (f ≫ a) (g ≫ b)).app X := by
  simp only [sides, ← c.F.map_comp, tensorHom_comp_tensorHom, whiskerLeft_comp]

theorem sides_id (A B X : C) : (c.sides (𝟙 A) (𝟙 B)).app X = 𝟙 _ := by
  change c.F.map (𝟙 A ⊗ₘ (X ◁ 𝟙 B)) = 𝟙 (c.F.obj (A ⊗ (X ⊗ B)))
  rw [whiskerLeft_id, id_tensorHom_id, c.F.map_id]

theorem sides_mono (f : A ⟶ D) (g : B ⟶ E) [IsSplitMono f] [IsSplitMono g] (X : C) :
    IsSplitMono ((c.sides f g).app X) := by
  refine IsSplitMono.mk' ⟨(c.sides (retraction f) (retraction g)).app X, ?_⟩
  rw [sides_comp, IsSplitMono.id, IsSplitMono.id, sides_id]

theorem sides_epi (f : A ⟶ D) (g : B ⟶ E) [IsSplitEpi f] [IsSplitEpi g] (X : C) :
    IsSplitEpi ((c.sides f g).app X) := by
  refine IsSplitEpi.mk' ⟨(c.sides (section_ f) (section_ g)).app X, ?_⟩
  rw [sides_comp, IsSplitEpi.id, IsSplitEpi.id, sides_id]

end TensorCut
end CatLib.Frobenius

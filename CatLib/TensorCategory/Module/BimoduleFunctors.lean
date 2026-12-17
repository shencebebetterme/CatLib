/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:29:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.TensorCategory.Module.BalancedRestriction

/-! # Functors between bimodule categories

A bimodule functor carries both lineators. The two ways of identifying
`X · F(m) · Y` with `F(X · m · Y)` agree with the two interchanges.
The right lineator is a left lineator for the reversed tensor category.
See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §3.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable (C D M N : Type*) [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]

/-- A functor `F : {}_C M_D → {}_C N_D` with compatible left and right lineators. -/
structure BimoduleFunctor extends ModuleFunctor C M N where
  [rightLinear : toFunctor.LeftLinear Dᴹᵒᵖ]
  interchange (X : C) (m : M) (Y : D) :
    μₗ (MonoidalRightAction.actionRight N Y) X (toFunctor.obj m) ≫
      μₗ toFunctor X m ⊵ᵣ Y ≫ μₗ toFunctor (mop Y) (X ⊙ₗ m) =
      X ⊴ₗ μₗ toFunctor (mop Y) m ≫ μₗ toFunctor X (m ⊙ᵣ Y) ≫
        toFunctor.map (μₗ (MonoidalRightAction.actionRight M Y) X m)
attribute [instance] BimoduleFunctor.rightLinear

namespace BimoduleFunctor
variable {C D M N}

/-- The right-equivariant functor `F(m · Y) ≅ F(m) · Y` viewed over `D^rev`. -/
def asRight (F : BimoduleFunctor C D M N) : ModuleFunctor Dᴹᵒᵖ M N := ⟨F.toFunctor⟩

/-- The identity has identity lineators for both actions. -/
def id (C D M) [Category* C] [Category* D] [Category* M] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] : BimoduleFunctor C D M M where
  toModuleFunctor := ModuleFunctor.id C M
  rightLinear := (ModuleFunctor.id Dᴹᵒᵖ M).linear
  interchange X m Y := by
    change _ ≫ 𝟙 _ ⊵ᵣ Y ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ 𝟙 _ ≫ _
    simp
    rfl

variable {T : Type*} [Category* T] [MonoidalLeftAction C T] [MonoidalRightAction D T] [BimoduleCategory C D T]

/-- Composition composes both lineators. The interchange for `G ∘ F` is
obtained by applying those of `G` and `F` successively. -/
def comp (F : BimoduleFunctor C D M N) (G : BimoduleFunctor C D N T) : BimoduleFunctor C D M T where
  toModuleFunctor := F.toModuleFunctor.comp G.toModuleFunctor
  rightLinear := (F.asRight.comp G.asRight).linear
  interchange X m Y := by
    let R := G.toFunctor
    change μₗ (MonoidalRightAction.actionRight T Y) X _ ≫
      (μₗ R X _ ≫ R.map (μₗ F.toFunctor X m)) ⊵ᵣ Y ≫
        μₗ R (mop Y) _ ≫ R.map (μₗ F.toFunctor (mop Y) _) =
      X ⊴ₗ (μₗ R (mop Y) _ ≫ R.map (μₗ F.toFunctor (mop Y) m)) ≫
        (μₗ R X _ ≫ R.map (μₗ F.toFunctor X _)) ≫ R.map (F.toFunctor.map _)
    have nat := μₗ_naturality_right R (mop Y) (μₗ F.toFunctor X m)
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    erw [reassoc_of% nat, reassoc_of% G.interchange, ← R.map_comp, ← R.map_comp, F.interchange]
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc, R.map_comp]
    erw [μₗ_naturality_right_assoc R X (μₗ F.toFunctor (mop Y) m)]
    rfl

/-- A bimodule transformation is a natural transformation satisfying both lineator squares. -/
structure Hom (F G : BimoduleFunctor C D M N) where
  hom : F.toFunctor ⟶ G.toFunctor
  left : IsModuleNatTrans C hom
  right : IsModuleNatTrans Dᴹᵒᵖ hom

namespace Hom
variable {F G : BimoduleFunctor C D M N}
@[ext] theorem ext {a b : Hom F G} (h : a.hom = b.hom) : a = b := by cases a; cases b; congr
def asLeft (a : Hom F G) : F.toModuleFunctor ⟶ G.toModuleFunctor := ⟨a.hom,a.left⟩
def asRight (a : Hom F G) : F.asRight ⟶ G.asRight := ⟨a.hom,a.right⟩
end Hom

instance : Category (BimoduleFunctor C D M N) where
  Hom := Hom
  id F := ⟨𝟙 _, fun X m => by simp, fun Y m => by simp⟩
  comp a b := ⟨a.hom ≫ b.hom, (a.asLeft ≫ b.asLeft).comm, (a.asRight ≫ b.asRight).comm⟩
  id_comp a := Hom.ext (Category.id_comp _)
  comp_id a := Hom.ext (Category.comp_id _)
  assoc a b c := Hom.ext (Category.assoc ..)

/-- Whiskering an equivariant transformation with a bimodule functor preserves both squares. -/
def whiskerLeft (F : BimoduleFunctor C D M N) {G H : BimoduleFunctor C D N T} (a : G ⟶ H) : F.comp G ⟶ F.comp H :=
  ⟨Functor.whiskerLeft F.toFunctor a.hom, (ModuleFunctor.whiskerLeft F.toModuleFunctor a.asLeft).comm,
    (ModuleFunctor.whiskerLeft F.asRight a.asRight).comm⟩

def whiskerRight {F G : BimoduleFunctor C D M N} (a : F ⟶ G) (H : BimoduleFunctor C D N T) : F.comp H ⟶ G.comp H :=
  ⟨Functor.whiskerRight a.hom H.toFunctor, (ModuleFunctor.whiskerRight a.asLeft H.toModuleFunctor).comm,
    (ModuleFunctor.whiskerRight a.asRight H.asRight).comm⟩

/-- A natural isomorphism respecting both actions on its forward map is a bimodule isomorphism. -/
def isoMk {F G : BimoduleFunctor C D M N} (e : F.toFunctor ≅ G.toFunctor)
    (l : IsModuleNatTrans C e.hom) (r : IsModuleNatTrans Dᴹᵒᵖ e.hom) : F ≅ G where
  hom := ⟨e.hom,l,r⟩
  inv := ⟨e.inv, l.inv e, r.inv e⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Bimodule functors form a category for each fixed source and target.
Forgetting the two actions sends a bimodule isomorphism to an ordinary natural isomorphism. -/
def forget : BimoduleFunctor C D M N ⥤ (M ⥤ N) where
  obj F := F.toFunctor
  map a := a.hom

/-- Fixing a bimodule functor on the source side gives precomposition. -/
def precompose (F : BimoduleFunctor C D M N) :
    BimoduleFunctor C D N T ⥤ BimoduleFunctor C D M T where
  obj := F.comp
  map := whiskerLeft F
  map_id _ := Hom.ext (by rfl)
  map_comp _ _ := Hom.ext (by rfl)

/-- Fixing a bimodule functor on the target side gives postcomposition. -/
def postcompose (G : BimoduleFunctor C D N T) :
    BimoduleFunctor C D M N ⥤ BimoduleFunctor C D M T where
  obj F := F.comp G
  map a := whiskerRight a G
  map_id _ := Hom.ext (Functor.whiskerRight_id ..)
  map_comp _ _ := Hom.ext (Functor.whiskerRight_comp ..)

def leftUnitor (F : BimoduleFunctor C D M N) : (id C D M).comp F ≅ F := by
  refine isoMk (Functor.leftUnitor F.toFunctor) ?_ ?_ <;> intro X m
  all_goals change (_ ≫ F.toFunctor.map (𝟙 _)) ≫ 𝟙 _ = _ ⊴ₗ 𝟙 _ ≫ _
  all_goals simp; rfl

def rightUnitor (F : BimoduleFunctor C D M N) : F.comp (id C D N) ≅ F := by
  refine isoMk (Functor.rightUnitor F.toFunctor) ?_ ?_ <;> intro X m
  all_goals change (𝟙 _ ≫ _) ≫ 𝟙 _ = _ ⊴ₗ 𝟙 _ ≫ _
  all_goals simp; rfl

variable {S : Type*} [Category* S] [MonoidalLeftAction C S] [MonoidalRightAction D S] [BimoduleCategory C D S]

def associator (F : BimoduleFunctor C D M N) (G : BimoduleFunctor C D N T) (H : BimoduleFunctor C D T S) :
    (F.comp G).comp H ≅ F.comp (G.comp H) := by
  refine isoMk (Functor.associator F.toFunctor G.toFunctor H.toFunctor) ?_ ?_ <;> intro X m
  all_goals change (_ ≫ H.toFunctor.map (_ ≫ _)) ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ (_ ≫ _) ≫ _
  all_goals simp; rfl

end BimoduleFunctor
end CatLib

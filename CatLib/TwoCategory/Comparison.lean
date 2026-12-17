/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:34:32 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Regular
public import CatLib.TwoCategory.Semisimple
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # The reconstruction comparison from an object of a bicategory

For an object `G`, precomposition makes `G ⟶ X` a left module over
`EndMonoidal G`. Postcomposition by `f : X ⟶ Y` is a strong module
functor with lineator the inverse associator. In a locally finite
semisimple bicategory this comparison takes values in `ModCat`.

See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, §1.4. The construction of the comparison does not presume
that `G` generates or that the comparison is a biequivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Comparison
open CategoryTheory Bicategory
open MonoidalCategory (MonoidalLeftAction)
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] (G : B) {X Y Z : B}

/-- The action of a loop `a` on `m : G ⟶ X` is `a ≫ m`. -/
@[instance_reducible] def action (X : B) : MonoidalLeftAction (G ⟶ G) (G ⟶ X) where
  actionObj a m := a ≫ m
  actionHomLeft η m := η ▷ m
  actionHomRight a {_ _} η := a ◁ η
  actionAssocIso a b m := α_ a b m
  actionUnitIso m := λ_ m
  actionHomRight_id := whiskerLeft_id
  id_actionHomLeft := id_whiskerRight
  actionHom_comp := by
    intro a b c x y z f g h i
    change (f ≫ g) ▷ x ≫ c ◁ (h ≫ i) =
      (f ▷ x ≫ b ◁ h) ≫ g ▷ y ≫ c ◁ i
    rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
      whisker_exchange_assoc]
  actionAssocIso_hom_naturality := by
    intro a b c d x y f g h
    change ((f ▷ c ≫ b ◁ g) ▷ x ≫ (b ≫ d) ◁ h) ≫ (α_ b d y).hom =
      (α_ a c x).hom ≫ f ▷ (c ≫ x) ≫ b ◁ (g ▷ x ≫ d ◁ h)
    bicategory
  actionUnitIso_hom_naturality f := by
    change (λ_ _).hom ≫ f = 𝟙 G ◁ f ≫ (λ_ _).hom
    bicategory
  whiskerLeft_actionHomLeft a {_ _} f m := whisker_assoc a f m
  whiskerRight_actionHomLeft c f m := by
    change (f ▷ c) ▷ m = (α_ _ _ _).hom ≫ f ▷ (c ≫ m) ≫ (α_ _ _ _).inv
    bicategory
  associator_actionHom a b c m := pentagon a b c m
  leftUnitor_actionHom a m := by
    change (λ_ a).hom ▷ m = (α_ _ _ _).hom ≫ (λ_ _).hom
    bicategory
  rightUnitor_actionHom a m := (triangle a m).symm

attribute [local instance] action

/-- Postcomposition `m ↦ m ≫ f`, with the module comparison
`a ≫ m ≫ f ≅ (a ≫ m) ≫ f`. -/
def moduleFunctor (f : X ⟶ Y) : ModuleFunctor (G ⟶ G) (G ⟶ X) (G ⟶ Y) where
  toFunctor := postcomp G f
  linear := {
    μₗ a m := (α_ a m f).inv
    δₗ a m := (α_ a m f).hom
    μₗ_naturality_left η m := by
      change η ▷ (m ≫ f) ≫ (α_ _ _ _).inv = (α_ _ _ _).inv ≫ (η ▷ m) ▷ f
      bicategory
    μₗ_naturality_right a {_ _} η := by
      change a ◁ (η ▷ f) ≫ (α_ _ _ _).inv = (α_ _ _ _).inv ≫ (a ◁ η) ▷ f
      bicategory
    μₗ_associativity a b m := by
      change (α_ (a ≫ b) m f).inv ≫ (α_ a b m).hom ▷ f =
        (α_ a b (m ≫ f)).hom ≫ a ◁ (α_ b m f).inv ≫ (α_ _ _ _).inv
      bicategory
    μₗ_unitality m := by
      change (λ_ (m ≫ f)).hom = (α_ _ _ _).inv ≫ (λ_ m).hom ▷ f
      bicategory
    δₗ_naturality_left η m := by
      change (η ▷ m) ▷ f ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ η ▷ (m ≫ f)
      bicategory
    δₗ_naturality_right a {_ _} η := by
      change (a ◁ η) ▷ f ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ a ◁ (η ▷ f)
      bicategory
    δₗ_associativity a b m := by
      change (α_ (a ≫ b) m f).hom ≫ (α_ a b (m ≫ f)).hom =
        (α_ a b m).hom ▷ f ≫ (α_ a (b ≫ m) f).hom ≫ a ◁ (α_ b m f).hom
      bicategory
    δₗ_unitality_inv m := by
      change (λ_ (m ≫ f)).inv = (λ_ m).inv ▷ f ≫ (α_ _ _ _).hom
      bicategory
    μₗ_comp_δₗ a m := (α_ a m f).inv_hom_id
    δₗ_comp_μₗ a m := (α_ a m f).hom_inv_id }

/-- A 2-cell `η : f ⟶ g` acts at `m` by `m ◁ η`. -/
def transformation {f g : X ⟶ Y} (η : f ⟶ g) : moduleFunctor G f ⟶ moduleFunctor G g where
  hom := (postcomposing G X Y).map η
  comm a m := by
    change (α_ a m f).inv ≫ (a ≫ m) ◁ η = a ◁ m ◁ η ≫ (α_ a m g).inv
    bicategory

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

/-- Finite semisimplicity makes `a ↦ a ≫ m` exact for each `m`. -/
theorem linearAction (X : B) : LinearModuleCategory (G ⟶ G) (G ⟶ X) k := by
  let := LocallyFiniteSemisimple.finite (k := k) G X
  let (a : G ⟶ G) := projective_of_semisimple
    (fun b : G ⟶ G => LocallyFiniteSemisimple.semisimple (k := k) b) a
  exact {
    additive_left a := inferInstanceAs (precomp X a).Additive
    linear_left a := inferInstanceAs ((precomp X a).Linear k)
    linear_right m := inferInstanceAs ((postcomp G m).Linear k)
    leftExact_right m := (exact_of_all_projective (postcomp G m)).1
    rightExact_right m := (exact_of_all_projective (postcomp G m)).2 }

/-- The comparison object at `X` has underlying category `G ⟶ X`. -/
def obj (X : B) : ModCat.{w,v} k (G ⟶ G) := by
  letI := LocallyFiniteSemisimple.finite (k := k) G X
  letI := linearAction G k X
  exact ModCat.of k (G ⟶ G) (G ⟶ X) (LocallyFiniteSemisimple.semisimple (k := k))

/-- The linear comparison on hom categories uses postcomposition
on 1-cells and whiskering on 2-cells. -/
def onHom (X Y : B) : (X ⟶ Y) ⥤ (obj G k X ⟶ obj G k Y) where
  obj f := ⟨moduleFunctor G f, (by
    let (m : G ⟶ X) := projective_of_semisimple
      (fun n : G ⟶ X => LocallyFiniteSemisimple.semisimple (k := k) n) m
    exact (exact_of_all_projective (postcomp G f)).2),
    inferInstanceAs ((postcomp G f).Linear k)⟩
  map η := ObjectProperty.homMk (transformation G η)
  map_id f := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext ((postcomposing G X Y).map_id f))
  map_comp η θ := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    ((postcomposing G X Y).map_comp η θ))

@[simp] theorem onHom_map_app {f g : X ⟶ Y} (η : f ⟶ g) (m : G ⟶ X) :
    ((onHom G k X Y).map η).hom.hom.app m = m ◁ η := rfl

instance onHom_additive (X Y : B) : (onHom G k X Y).Additive where
  map_add {f g η θ} := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    exact LocallyAdditive.whiskerLeft_add m η θ

instance onHom_linear (X Y : B) : (onHom G k X Y).Linear k where
  map_smul η r := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    exact LocallyLinear.whiskerLeft_smul m r η

/-- Postcomposing by the identity has comparison `ρ_ m : m ≫ 𝟙 X ≅ m`. -/
def unitIso (X : B) : (onHom G k X X).obj (𝟙 X) ≅ 𝟙 (obj G k X) :=
  ObjectProperty.isoMk _ (ModuleFunctor.isoMk
    (F := moduleFunctor G (𝟙 X)) (G := ModuleFunctor.id (G ⟶ G) (G ⟶ X))
    (rightUnitorNatIso G X)
    (by
      intro a m
      change (α_ a m (𝟙 X)).inv ≫ (ρ_ (a ≫ m)).hom = a ◁ (ρ_ m).hom ≫ 𝟙 _
      bicategory)
    (by
      intro a m
      change 𝟙 _ ≫ (ρ_ (a ≫ m)).inv = a ◁ (ρ_ m).inv ≫ (α_ a m (𝟙 X)).inv
      bicategory))

/-- The compositor `m ≫ f ≫ g ≅ (m ≫ f) ≫ g` is the inverse associator. -/
def compIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (onHom G k X Z).obj (f ≫ g) ≅ (onHom G k X Y).obj f ≫ (onHom G k Y Z).obj g :=
  ObjectProperty.isoMk _ (ModuleFunctor.isoMk
    (F := moduleFunctor G (f ≫ g)) (G := (moduleFunctor G f).comp (moduleFunctor G g))
    (associatorNatIsoLeft G f g).symm
    (by
      intro a m
      change (α_ a m (f ≫ g)).inv ≫ (α_ (a ≫ m) f g).inv =
        a ◁ (α_ m f g).inv ≫ (α_ a (m ≫ f) g).inv ≫ (α_ a m f).inv ▷ g
      bicategory)
    (by
      intro a m
      change ((α_ a (m ≫ f) g).inv ≫ (α_ a m f).inv ▷ g) ≫ (α_ (a ≫ m) f g).hom =
        a ◁ (α_ m f g).hom ≫ (α_ a m (f ≫ g)).inv
      bicategory))

/-- The comparison pseudofunctor `X ↦ (G ⟶ X)`, acting by postcomposition
with compositor `compIso G k f g` and unit comparison `unitIso G k X`. -/
def pseudofunctor : Pseudofunctor B (ModCat.{w,v} k (G ⟶ G)) where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (obj G k) (onHom G k)
  mapId := unitIso G k
  mapComp := compIso G k
  map₂_whisker_left {X Y Z} f g h η := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change G ⟶ X at m
    change m ◁ f ◁ η = (α_ m f g).inv ≫ (m ≫ f) ◁ η ≫ (α_ m f h).hom
    bicategory
  map₂_whisker_right {X Y Z} {f g} η h := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change G ⟶ X at m
    change m ◁ η ▷ h = (α_ m f h).inv ≫ (m ◁ η) ▷ h ≫ (α_ m g h).hom
    bicategory
  map₂_associator {X Y Z T} f g h := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change G ⟶ X at m
    change m ◁ (α_ f g h).hom = (α_ m (f ≫ g) h).inv ≫ (α_ m f g).inv ▷ h ≫
      𝟙 _ ≫ (α_ (m ≫ f) g h).hom ≫ (α_ m f (g ≫ h)).hom
    bicategory
  map₂_left_unitor {X Y} f := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change G ⟶ X at m
    change m ◁ (λ_ f).hom = (α_ m _ f).inv ≫ (ρ_ m).hom ▷ f ≫ 𝟙 _
    bicategory
  map₂_right_unitor {X Y} f := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change G ⟶ X at m
    change m ◁ (ρ_ f).hom = (α_ m f _).inv ≫ (ρ_ (m ≫ f)).hom ≫ 𝟙 _
    bicategory

/-- The comparison is a local equivalence on arrows out of `G`.
Indeed `obj G k G` is the regular module. Following the comparison
by evaluation at its unit gives `f ↦ 𝟙 G ≫ f`, naturally isomorphic
to the identity. -/
theorem onHom_from_base_isEquivalence [HasAdjoints B] (Y : B) :
    (onHom G k G Y).IsEquivalence := by
  let := endMultifusion k G
  let E : (obj G k G ⟶ obj G k Y) ≌ (G ⟶ Y) := ModCat.regularHom (obj G k Y)
  let i : onHom G k G Y ⋙ E.functor ≅ 𝟭 (G ⟶ Y) := leftUnitorNatIso G Y
  let : (onHom G k G Y ⋙ E.functor).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right (onHom G k G Y) E.functor

end CatLib.TwoCategory.Comparison

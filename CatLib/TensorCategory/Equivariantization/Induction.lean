/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:08:57 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Abelian
public import CatLib.TensorCategory.Equivariantization.Coherence
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Group.Units.Equiv

/-! # The induced equivariant object

For an action of a finite group on an abelian category,
`Ind X = ⨁ g, T g X`. The action takes the translated summand
`T g (T h X)` to summand `g*h` by the multiplication isomorphism.
This construction needs no invertibility assumption on `|G|`.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts preservesBiproduct_of_preservesProduct

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C] [Abelian C]
  [Finite G]

/-- The family of translates `g ↦ T g X`. -/
abbrev orbit (G : Type*) [Group G] [CategoricalGroupAction G C] (X : C) : G → C :=
  fun g => (act C g).obj X

/-- The action of `g` permutes the summands of the orbit sum by left multiplication. -/
def inductionAction (X : C) (g : G) :
    (act C g).obj (⨁ orbit G X) ≅ ⨁ orbit G X :=
  (act C g).mapBiproduct (orbit G X) ≪≫
    biproduct.whiskerEquiv (Equiv.mulLeft g) (fun h => ((mulIso C g h).app X).symm)

/-- On the `h`-summand the action map is `γ(g,h)` followed by inclusion at `g*h`. -/
@[reassoc] theorem ι_inductionAction (X : C) (g h : G) :
    (act C g).map (biproduct.ι (orbit G X) h) ≫ (inductionAction X g).hom =
      (mulIso C g h).hom.app X ≫ biproduct.ι (orbit G X) (g*h) := by
  have t : (act C g).map (biproduct.ι (orbit G X) h) ≫
      ((act C g).mapBiproduct (orbit G X)).hom =
      biproduct.ι ((act C g).obj ∘ orbit G X) h := by
    apply (cancel_mono ((act C g).mapBiproduct (orbit G X)).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.mapBiproduct_inv,
      biproduct.ι_desc]
  rw [inductionAction, Iso.trans_hom, ← Category.assoc, t, biproduct.whiskerEquiv_hom,
    biproduct.ι_desc]
  rfl

/-- An arrow out of the translate of a biproduct is determined on its summands. -/
theorem mapBiproduct_ext {J : Type*} [Finite J] (F : C ⥤ C) [F.IsEquivalence]
    (B : J → C) {Y : C} {p q : F.obj (⨁ B) ⟶ Y}
    (h : ∀ i, F.map (biproduct.ι B i) ≫ p = F.map (biproduct.ι B i) ≫ q) : p = q :=
  (isColimitOfPreserves F (biproduct.isColimit B)).hom_ext fun j => h j.as

/-- Projection to summand `g*h` after acting by `g` uses only summand `h`. -/
@[reassoc] theorem inductionAction_π (X : C) (g h : G) :
    (inductionAction X g).hom ≫ biproduct.π (orbit G X) (g*h) =
      (act C g).map (biproduct.π (orbit G X) h) ≫ (mulIso C g h).hom.app X := by
  apply mapBiproduct_ext (act C g) (orbit G X)
  intro i
  rw [ι_inductionAction_assoc, ← Category.assoc ((act C g).map _)
    ((act C g).map _), ← Functor.map_comp]
  by_cases e : i = h
  · subst i
    rw [biproduct.ι_π_self, biproduct.ι_π_self, (act C g).map_id, Category.comp_id, Category.id_comp]
  · rw [biproduct.ι_π_ne _ (fun eq => e (mul_left_cancel eq)), biproduct.ι_π_ne _ e,
      Functor.map_zero, comp_zero, zero_comp]

/-- The orbit sum as an object of `Cᴳ`. -/
def induced (G : Type*) [Group G] [Finite G] [CategoricalGroupAction G C] (X : C) :
    EquivariantObject G C where
  obj := ⨁ orbit G X
  u := inductionAction X
  mul g h := by
    apply mapBiproduct_ext (act C h ⋙ act C g) (orbit G X)
    intro i
    rw [(mulIso C g h).hom.naturality_assoc, ι_inductionAction, Functor.comp_map,
      ← Category.assoc, ← Functor.map_comp, ι_inductionAction, Functor.map_comp,
      Category.assoc, ι_inductionAction, mulIso_assoc_assoc,
      CategoricalGroupAction.eqToHom_comp (mul_assoc g h i) (biproduct.ι (orbit G X))]

/-- Induction sends `f` to the direct sum of the maps `T g f`. -/
def induction (G C : Type*) [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] : C ⥤ EquivariantObject G C where
  obj := induced G
  map {X Y} f := {
    hom := biproduct.map (f := orbit G X) (g := orbit G Y) (fun i => (act C i).map f)
    comm g := by
      apply mapBiproduct_ext (act C g) (orbit G X)
      intro h
      change _ ≫ (inductionAction X g).hom ≫ _ = _ ≫ _ ≫ (inductionAction Y g).hom
      rw [ι_inductionAction_assoc, biproduct.ι_map, ← Category.assoc ((act C g).map _)
        ((act C g).map _), ← Functor.map_comp, biproduct.ι_map, Functor.map_comp,
        Category.assoc, ι_inductionAction]
      exact ((mulIso C g h).hom.naturality_assoc f _).symm }
  map_id X := by
    apply Hom.ext
    dsimp only [id_hom, induced]
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_map, (act C i).map_id, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f p := by
    apply Hom.ext
    dsimp only [comp_hom, induced]
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_map, biproduct.ι_map_assoc, biproduct.ι_map, Functor.map_comp, Category.assoc]

/-- Inclusion of the identity translate `X ≅ T 1 X` into the induced object. -/
def inductionι (G : Type*) [Group G] [Finite G] [CategoricalGroupAction G C] (X : C) :
    X ⟶ ((induction G C).obj X).obj :=
  (oneIso G C).inv.app X ≫ biproduct.ι (orbit G X) 1

/-- Projection onto the identity translate followed by `T 1 X ≅ X`. -/
def inductionπ (G : Type*) [Group G] [Finite G] [CategoricalGroupAction G C] (X : C) :
    ((induction G C).obj X).obj ⟶ X :=
  biproduct.π (orbit G X) 1 ≫ (oneIso G C).hom.app X

@[reassoc (attr := simp)] theorem inductionι_π (G : Type*) [Group G] [Finite G]
    [CategoricalGroupAction G C] (X : C) : inductionι G X ≫ inductionπ G X = 𝟙 X := by
  rw [inductionι, inductionπ, Category.assoc, biproduct.ι_π_self_assoc, Iso.inv_hom_id_app]
  rfl

end CatLib.EquivariantObject

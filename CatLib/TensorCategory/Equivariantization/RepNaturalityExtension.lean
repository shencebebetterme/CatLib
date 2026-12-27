/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:04:39 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepEvaluation
public import CatLib.TensorCategory.Equivariantization.RepNaturality

/-! # Extending naturality from equivariant maps

A monoidal transformation over Rep(G) commutes with every column of
every representation, hence with the evaluations of the internal
representations of morphism spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k G : Type u} [Field k] [Group G] {C D : Type*} [Category* C] [Category* D]

/-- The image of a column tensored on the right by an object. -/
@[reassoc] theorem map_column [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.LaxMonoidal] {P : C} (v : 𝟙_ C ⟶ P) (X : C) :
    L.map ((λ_ X).inv ≫ v ▷ X) =
      (λ_ (L.obj X)).inv ≫ (ε L ≫ L.map v) ▷ L.obj X ≫ μ L P X := by
  rw [L.map_comp, ← left_unitality_inv, comp_whiskerRight, Category.assoc,
    Category.assoc, Category.assoc, μ_natural_left]

private theorem column_square [MonoidalCategory D] {P Q X Y : D} (p : 𝟙_ D ⟶ P)
    (q : 𝟙_ D ⟶ Q) (g : P ⟶ Q) (f : X ⟶ Y) (h : p ≫ g = q) :
    (λ_ X).inv ≫ p ▷ X ≫ (g ⊗ₘ f) = f ≫ (λ_ Y).inv ≫ q ▷ Y := by
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc (p ▷ X), ← comp_whiskerRight, h,
    ← whisker_exchange, ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

variable [TensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [TensorCategory k D] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    (F H : ModuleFunctor (Discrete G) C D)
    [F.toFunctor.Monoidal] [F.toFunctor.Additive] [F.toFunctor.Linear k]
    [H.toFunctor.Monoidal] [H.toFunctor.Additive] [H.toFunctor.Linear k]
    (hF : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal)
    (hH : ∀ g : G, (lineatorIso H.toFunctor g).hom.IsMonoidal)
    (a : mapFunctor F ⟶ mapFunctor H)

local notation "E" => EquivariantObject G C
local notation "P" V => RegularRep.object C V
local notation "j" V => FiniteCopower.ι k V (𝟙_ C)
local notation "T" => F.toFunctor
local notation "S" => H.toFunctor

/-- Naturality over the marking detects naturality for arbitrary underlying morphisms. -/
theorem naturality_of_rep
    (mon : letI := mapFunctorMonoidal F hF
           letI := mapFunctorMonoidal H hH
           a.IsMonoidal)
    (comm : ∀ V : FDRep k G, (RegularRep.comparison F k hF).hom.app V ≫ a.app (P V) =
      (RegularRep.comparison H k hH).hom.app V)
    (X Y : E) (f : X.obj ⟶ Y.obj) :
    (T).map f ≫ (a.app Y).hom = (a.app X).hom ≫ (S).map f := by
  obtain ⟨V,e,p,col⟩ := exists_equivariantEvaluation k X Y
  obtain ⟨v,rfl⟩ := e.surjective f
  let z := (λ_ X.obj).inv ≫ (j V) v ▷ X.obj
  have ev : z ≫ p.hom = e v := by unfold z; erw [Category.assoc, col, Iso.inv_hom_id_assoc]
  have hp : (ε (T) ≫ (T).map ((j V) v)) ≫ (a.app (P V)).hom =
      ε (S) ≫ (S).map ((j V) v) := by
    rw [← RegularRep.ι_comparisonBase, ← RegularRep.ι_comparisonBase, Category.assoc]
    exact congrArg (fun h => FiniteCopower.ι k V (𝟙_ D) v ≫ h.hom) (comm V)
  have ht : μ (T) (P V).obj X.obj ≫ (a.app ((P V) ⊗ X)).hom =
      ((a.app (P V)).hom ⊗ₘ (a.app X).hom) ≫ μ (S) (P V).obj X.obj :=
    congrArg Hom.hom (mon.tensor (P V) X)
  have np : (T).map p.hom ≫ (a.app Y).hom =
      (a.app ((P V) ⊗ X)).hom ≫ (S).map p.hom := congrArg Hom.hom (a.naturality p)
  have hz : (T).map z ≫ (a.app ((P V) ⊗ X)).hom = (a.app X).hom ≫ (S).map z := by
    unfold z
    erw [map_column, map_column, Category.assoc, Category.assoc, ht,
      ← Category.assoc _ (_ ⊗ₘ _), ← Category.assoc (λ_ _).inv,
      column_square _ _ _ _ hp]
    simp only [Category.assoc]
    rfl
  rw [← ev, (T).map_comp z p.hom, (S).map_comp z p.hom, Category.assoc, np,
    ← Category.assoc, hz, Category.assoc]

end CatLib.EquivariantObject

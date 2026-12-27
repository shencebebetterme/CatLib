/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:01:04 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence

/-! # Biequivalences

Use local equivalences of hom categories and essential surjectivity on
objects up to adjoint equivalence. A chosen global inverse is unnecessary.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
variable {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D] {X Y Z : B}

/-- Reverse an equivalence, adjusting the new counit to ensure the triangles. -/
def reverse (e : Bicategory.Equivalence X Y) : Bicategory.Equivalence Y X :=
  Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm

/-- Compose adjoint equivalences using the unit and counit of the composite adjunction. -/
def chain (e : Bicategory.Equivalence X Y) (d : Bicategory.Equivalence Y Z) :
    Bicategory.Equivalence X Z :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := e.hom ≫ d.hom) (g := d.inv ≫ e.inv)
    (e.unit ≪≫ (ρ_ e.hom).symm ▷ᵢ e.inv ≪≫
      (e.hom ◁ᵢ d.unit) ▷ᵢ e.inv ≪≫ (α_ _ _ _).symm ▷ᵢ e.inv ≪≫ α_ _ _ _)
    ((α_ _ _ _).symm ≪≫ (α_ _ _ _) ▷ᵢ d.hom ≪≫
      (d.inv ◁ᵢ e.counit) ▷ᵢ d.hom ≪≫ (ρ_ d.inv) ▷ᵢ d.hom ≪≫ d.counit)

/-- A pseudofunctor transports equivalences by its unit and composition comparisons. -/
def mapEquivalence (F : Pseudofunctor B C) (e : Bicategory.Equivalence X Y) :
    Bicategory.Equivalence (F.obj X) (F.obj Y) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := F.map e.hom) (g := F.map e.inv)
    ((F.mapId X).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp _ _)
    ((F.mapComp _ _).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId Y)

/-- Postcomposition with an object equivalence is a local equivalence. -/
noncomputable def postcompEquivalence (e : Bicategory.Equivalence X Y) (Z : B) :
    CategoryTheory.Equivalence (Z ⟶ X) (Z ⟶ Y) :=
  CategoryTheory.Equivalence.mk (postcomp Z e.hom) (postcomp Z e.inv)
    ((rightUnitorNatIso Z X).symm ≪≫ (postcomposing Z X X).mapIso e.unit ≪≫
      (associatorNatIsoLeft Z e.hom e.inv).symm)
    (associatorNatIsoLeft Z e.inv e.hom ≪≫ (postcomposing Z Y Y).mapIso e.counit ≪≫
      rightUnitorNatIso Z Y)

/-- Precomposition with the inverse equivalence is a local equivalence. -/
noncomputable def precompInvEquivalence (e : Bicategory.Equivalence X Y) (Z : B) :
    CategoryTheory.Equivalence (X ⟶ Z) (Y ⟶ Z) :=
  CategoryTheory.Equivalence.mk (precomp Z e.inv) (precomp Z e.hom)
    ((leftUnitorNatIso X Z).symm ≪≫ (precomposing X X Z).mapIso e.unit ≪≫
      associatorNatIsoRight e.hom e.inv Z)
    ((associatorNatIsoRight e.inv e.hom Z).symm ≪≫ (precomposing Y Y Z).mapIso e.counit ≪≫
      leftUnitorNatIso Y Z)

/-- Local equivalences and essential surjectivity up to equivalence
are the two tests on a pseudofunctor `F : B ⥤ᵖ C`. -/
class IsBiequivalence (F : Pseudofunctor B C) : Prop where
  onHom (X Y : B) : (F.mapFunctor X Y).IsEquivalence
  onObjects (Y : C) : ∃ X : B, Nonempty (Bicategory.Equivalence (F.obj X) Y)

/-- A biequivalence with the forward pseudofunctor specified. -/
structure Biequivalence (B C : Type*) [Bicategory B] [Bicategory C] where
  functor : Pseudofunctor B C
  isBiequivalence : IsBiequivalence functor

instance identity_isBiequivalence (B : Type*) [Bicategory B] :
    IsBiequivalence (Pseudofunctor.id B) where
  onHom X Y := inferInstanceAs (𝟭 (X ⟶ Y)).IsEquivalence
  onObjects Y := ⟨Y, ⟨Bicategory.Equivalence.id Y⟩⟩

/-- Composition is locally a composite of equivalences. Essential
surjectivity follows by pasting the two witnesses in the target. -/
theorem IsBiequivalence.comp {F : Pseudofunctor B C} {G : Pseudofunctor C D}
    (hf : IsBiequivalence F) (hg : IsBiequivalence G) : IsBiequivalence (F.comp G) where
  onHom X Y := by
    let := hf.onHom X Y
    let := hg.onHom (F.obj X) (F.obj Y)
    exact inferInstanceAs (F.mapFunctor X Y ⋙ G.mapFunctor (F.obj X) (F.obj Y)).IsEquivalence
  onObjects Z := by
    obtain ⟨Y, ⟨d⟩⟩ := hg.onObjects Z
    obtain ⟨X, ⟨e⟩⟩ := hf.onObjects Y
    exact ⟨X, ⟨chain (mapEquivalence G e) d⟩⟩

end CatLib.TwoCategory

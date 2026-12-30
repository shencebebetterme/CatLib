/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:26:16 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.Whitehead
public import CatLib.TwoCategory.Diagram.Operations
public import CatLib.TwoCategory.MapStrongTrans

/-! # Lifting pseudonatural transformations

For a locally fully faithful pseudofunctor, a componentwise lift of a
strong transformation extends canonically to a strong transformation.
The specified isomorphisms form a modification. Only the comparison
squares need to be lifted through the local functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {A B J : Type*} [Bicategory A] [Bicategory B] [Bicategory J]
  (F : A ⥤ᵖ B) {T U : J ⥤ᵖ A}
  (η : T.comp F ⟶ U.comp F) (p : ∀ j, T.obj j ⟶ U.obj j)
  (e : ∀ j, η.app j ≅ F.map (p j))

namespace Transform

/-- Put the chosen images at the vertices before applying full faithfulness. -/
abbrev marked : T.comp F ⟶ U.comp F :=
  Gray.Loop.replace η (fun j => F.map (p j)) e

theorem marked_app (j : J) : (marked F η p e).app j = F.map (p j) := rfl

variable [∀ a b, (F.mapFunctor a b).Full] [∀ a b, (F.mapFunctor a b).Faithful]

/-- Lift the naturality square after inserting the two composition comparisons. -/
def edge {i j : J} (f : i ⟶ j) : T.map f ≫ p j ≅ p i ≫ U.map f :=
  (F.mapFunctor (T.obj i) (U.obj j)).preimageIso
    (F.mapComp _ _ ≪≫ (marked F η p e).naturality f ≪≫ (F.mapComp _ _).symm)

theorem map_edge {i j : J} (f : i ⟶ j) :
    F.map₂ (edge F η p e f).hom = (F.mapComp (T.map f) (p j)).hom ≫
      ((marked F η p e).naturality f).hom ≫ (F.mapComp (p i) (U.map f)).inv := by
  exact (F.mapFunctor (T.obj i) (U.obj j)).map_preimage
    (X := T.map f ≫ p j) (Y := p i ≫ U.map f) _

end Transform

variable [∀ a b, (F.mapFunctor a b).Full] [∀ a b, (F.mapFunctor a b).Faithful]
open Transform

/-- The pseudonatural transformation with the prescribed vertices. -/
def liftTransformation : T ⟶ U where
  app := p
  naturality f := edge F η p e f
  naturality_naturality {a b f g} w := by
    apply (F.mapFunctor (T.obj a) (U.obj b)).map_injective
    change F.map₂ _ = F.map₂ _
    have h := congrArg (fun z => (F.mapComp (T.map f) (p b)).hom ≫ z ≫
      (F.mapComp (p a) (U.map g)).inv)
      ((marked F η p e).naturality_naturality w)
    simpa [map_edge, -StrongTrans.naturality_naturality] using! h
  naturality_id a := by
    apply (F.mapFunctor (T.obj a) (U.obj a)).map_injective
    change F.map₂ _ = F.map₂ _
    have h := congrArg (fun z => (F.mapComp (T.map (𝟙 a)) (p a)).hom ≫ z ≫
      F.map (p a) ◁ (F.mapId (U.obj a)).inv ≫ (F.mapComp (p a) (𝟙 _)).inv)
      ((marked F η p e).naturality_id a)
    simpa [map_edge, marked_app, Whitehead.map₂_rightUnitor_inv',
      -StrongTrans.naturality_id] using! h
  naturality_comp {a b c} f g := by
    apply (F.mapFunctor (T.obj a) (U.obj c)).map_injective
    change F.map₂ _ = F.map₂ _
    have h := congrArg (fun z => (F.mapComp (T.map (f ≫ g)) (p c)).hom ≫ z ≫
      F.map (p a) ◁ (F.mapComp (U.map f) (U.map g)).inv ≫
      (F.mapComp (p a) (U.map f ≫ U.map g)).inv)
      ((marked F η p e).naturality_comp f g)
    simpa [map_edge, marked_app, Whitehead.map₂_associator_inv',
      -StrongTrans.naturality_comp] using! h

/-- The original comparison at every vertex is the given isomorphism. -/
def liftTransformationIso :
    Iso (C := T.comp F ⟶ U.comp F) η (mapStrongTrans F (liftTransformation F η p e)) :=
  StrongTrans.isoMk e fun {i j} f => by
    have h := (Gray.Loop.replaceIso η (fun j => F.map (p j)) e).hom.as.naturality f
    change _ ◁ (e j).hom ≫ ((marked F η p e).naturality f).hom =
      (η.naturality f).hom ≫ (e i).hom ▷ _ at h
    change _ ◁ (e j).hom ≫ (F.mapComp _ _).inv ≫ F.map₂ (edge F η p e f).hom ≫
      (F.mapComp _ _).hom = _
    rw [map_edge]
    simpa only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id] using! h

end CatLib.TwoCategory.Diagram

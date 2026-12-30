/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:19:50 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Module.Induced

/-! # Diagrams in an induced bicategory

A relabelling of the objects of a diagram lifts the entire pseudofunctor
to an induced bicategory. The 1-cells, 2-cells and comparisons retain
their original values. Object labels need not be injective.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {J X B : Type*} [Bicategory J] [Bicategory B] (p : X → B)

/-- Reindex a pseudofunctor by replacing only its object labels. -/
def inducedDiagram (T : J ⥤ᵖ B) (g : J → X) (h : T.obj = p ∘ g) :
    letI := inducedBicategory p
    J ⥤ᵖ X := by
  let := inducedBicategory p
  let reindex (S : J ⥤ᵖ B) (eq : S.obj = p ∘ g) : J ⥤ᵖ X := by
    rcases S with ⟨⟨⟨⟨s,m⟩,n⟩,d,c⟩,i,k,l,r,a,u,v⟩
    change s = p ∘ g at eq
    subst s
    exact ⟨⟨⟨⟨g,m⟩,n⟩,d,c⟩,i,k,l,r,a,u,v⟩
  exact reindex
    ⟨⟨⟨⟨T.obj,@T.map⟩,@T.map₂⟩,@T.map₂_id,@T.map₂_comp⟩,T.mapId,@T.mapComp,
      @T.map₂_whisker_left,@T.map₂_whisker_right,@T.map₂_associator,
      @T.map₂_left_unitor,@T.map₂_right_unitor⟩ h

/-- Adjoint equivalences lift along the projection to any pair of labels. -/
def inducedEquivalence {x y : X} (E : Bicategory.Equivalence (p x) (p y)) :
    letI := inducedBicategory p
    Bicategory.Equivalence x y := by
  let := inducedBicategory p
  exact Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := (show x ⟶ y from E.hom)) (g := (show y ⟶ x from E.inv)) E.unit E.counit

end CatLib.TwoCategory

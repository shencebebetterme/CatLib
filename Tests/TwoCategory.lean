/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:38 +08:00
-/
import CatLib.TwoCategory.Components
import CatLib.TwoCategory.Single
import CatLib.TwoCategory.Sums

open CategoryTheory Bicategory Limits CatLib CatLib.TwoCategory

variable {B : Type*} [Bicategory B] {X Y Z : B}

example (f : X ⟶ X) (g : X ⟶ X) (a : Bicategory.Adjunction f g) :
    (adjunctionEquivPairing f g a).coevaluation' = a.unit := rfl

example {ι : Type*} {D : ι → B} (p : ProductCone D X) (q : ProductCone D Y) :
    Nonempty (Bicategory.Equivalence X Y) := ⟨p.unique q⟩

example {ι : Type*} {D : ι → B} (p : ProductCone D X) {f g : Z ⟶ X}
    (w : ∀ i, f ≫ p.π i ⟶ g ≫ p.π i) : ∃! u : f ⟶ g, ∀ i, u ▷ p.π i = w i :=
  p.existsUnique_cell w

example {ι : Type*} {D : ι → B} (p : CoproductCocone D X) (q : CoproductCocone D Y) :
    Nonempty (Bicategory.Equivalence X Y) := ⟨p.unique q⟩

example {ι : Type*} {D : ι → B} (p : CoproductCocone D X) {f g : X ⟶ Z}
    (w : ∀ i, p.ι₀ i ≫ f ⟶ p.ι₀ i ≫ g) : ∃! u : f ⟶ g, ∀ i, p.ι₀ i ◁ u = w i :=
  p.existsUnique_cell w

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [HasAdjoints B]

include k in
example [SimpleObject Y] {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ¬ IsZero f) (hg : ¬ IsZero g) :
    Linked Z X := Linked.symm (B := B) ⟨f ≫ g, comp_ne_zero k hf hg⟩

example [IsAlgClosed k] [SimpleObject X] : Nonempty (FusionCategory k (X ⟶ X)) :=
  ⟨endFusion k X⟩

example (C : Type*) [Category* C] [MultifusionCategory k C] :
    LocallyFiniteSemisimple k (MonoidalSingleObj C) := inferInstance

#print axioms TwoCategory.IsBiequivalence.comp
#print axioms TwoCategory.ProductCone.unique
#print axioms TwoCategory.ProductCone.liftπ
#print axioms TwoCategory.ProductCone.existsUnique_cell
#print axioms TwoCategory.CoproductCocone.ιDesc
#print axioms TwoCategory.CoproductCocone.hom_ext
#print axioms TwoCategory.CoproductCocone.unique
#print axioms TwoCategory.CoproductCocone.existsUnique_cell
#print axioms TwoCategory.rightAdjointIso_trans
#print axioms TwoCategory.leftAdjointIso
#print axioms TwoCategory.adjunctionEquivPairing
#print axioms TwoCategory.endRigid
#print axioms TwoCategory.precompLinear
#print axioms TwoCategory.postcompLinear
#print axioms TwoCategory.single_hasAdjoints_iff
#print axioms TwoCategory.singleLocallyFinite
#print axioms TwoCategory.end_isMultifusion
#print axioms TwoCategory.end_isFusion_of_split
#print axioms TwoCategory.end_isFusion
#print axioms TwoCategory.endFusion
#print axioms TwoCategory.counit_isSplitEpi
#print axioms TwoCategory.comp_ne_zero
#print axioms TwoCategory.Linked.symm
#print axioms TwoCategory.componentSetoid

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adjoints of module transformations through a free retraction.
-/
public import Canon.CategoryTheory.Bicategory.Linear.KLinear
public import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
public import Canon.Lemmas.Bicategory.SquareCalculus
public import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
public import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
public import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RetractAdjoint
public import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

@[expose] public section
/-! # Adjoints through a free retraction -/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

/-- An adjunction transports along an isomorphism of the right adjoint. -/
def adjOfIsoRight {B : Type u₂} [Bicategory.{w₂, v₂} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}
    (adj : f ⊣ g) (i : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ i.hom
  counit := i.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc leftZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ f ◁ (i.hom ≫ i.inv) ▷ f ⊗≫ f ◁ adj.counit := by
          rw [leftZigzag]; bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [i.hom_inv_id, leftZigzag]; bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc rightZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = g' ◁ adj.unit ⊗≫ (g' ◁ f ◁ i.hom ≫ i.inv ▷ (f ≫ g')) ⊗≫ adj.counit ▷ g' := by
          rw [rightZigzag]; bicategory
      _ = (g' ◁ adj.unit ≫ i.inv ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ i.hom ≫ adj.counit ▷ g') := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange, rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [i.inv_hom_id]; bicategory

end CategoryTheory.Bicategory

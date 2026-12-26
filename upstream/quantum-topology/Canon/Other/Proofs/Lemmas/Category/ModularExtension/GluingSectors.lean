/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.ModularExtension
public import Canon.Other.Proofs.Category.ReverseBraided
public import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Existence
public import Canon.Other.Proofs.Lemmas.Category.Fusion.Embedding
public import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizer
public import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image
public import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim
public import Canon.Other.Proofs.Lemmas.Category.Rigidity.SimpleDuals
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Retract

@[expose] public section
/-! # The sectors of a gluing of two extensions -/

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal (μ)

namespace Canon

universe v v₁ v₂ v₃ u u₁ u₂ u₃

section Monodromy

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- A factor centralizing an object does not change its double braiding by `-1`. -/
theorem monodromy_tensor_eq_neg [MonoidalPreadditive C] {X Y W : C} (hX : Centralizes X W)
    (hY : (β_ Y W).hom ≫ (β_ W Y).hom = -𝟙 _) :
    (β_ (X ⊗ Y) W).hom ≫ (β_ W (X ⊗ Y)).hom = -𝟙 _ := by
  have hw : ∀ {U : C}, X ◁ (-𝟙 U) = -𝟙 (X ⊗ U) := fun {U} =>
    ((tensorLeft X).map_neg).trans (by simp)
  calc _ = (α_ X Y W).hom ≫ X ◁ (β_ Y W).hom ≫ (α_ X W Y).inv ≫
        ((β_ X W).hom ≫ (β_ W X).hom) ▷ Y ≫ (α_ X W Y).hom ≫ X ◁ (β_ W Y).hom ≫
          (α_ X Y W).inv := by
        simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    _ = (α_ X Y W).hom ≫ X ◁ ((β_ Y W).hom ≫ (β_ W Y).hom) ≫ (α_ X Y W).inv := by
        rw [show (β_ X W).hom ≫ (β_ W X).hom = 𝟙 _ from hX]
        simp
    _ = _ := by simp [hY, hw]

end Monodromy

end Canon

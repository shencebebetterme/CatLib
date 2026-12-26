/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

@[expose] public section
universe w v u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

def IsEquivalence {a b : B} (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)

variable (B) in
def Equivalent (a b : B) : Prop :=
  ∃ f : a ⟶ b, IsEquivalence f

end CategoryTheory.Bicategory

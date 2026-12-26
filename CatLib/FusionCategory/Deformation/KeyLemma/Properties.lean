/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Ocneanu.KeyLemma.
-/
module
/-
First-order changes of the constraints of a monoidal category and first-order gauges.
-/
public import CatLib.FusionCategory.Deformation.KeyLemma

@[expose] public section
/-! # First-order changes of the constraints and first-order gauges -/

namespace CatLib.TensorCategory.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The linearised pentagon and triangle identities. -/
structure Change.IsCocycle (c : Change C) : Prop where
  pentagon : ∀ W X Y Z : C,
    c.a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ c.a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ c.a X Y Z =
    c.a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom + (α_ (W ⊗ X) Y Z).hom ≫ c.a W X (Y ⊗ Z)
  triangle : ∀ X Y : C,
    c.a X (𝟙_ C) Y ≫ X ◁ (λ_ Y).hom + (α_ X (𝟙_ C) Y).hom ≫ X ◁ c.l Y = c.r X ▷ Y

/-- The change `c` is the one produced by the first-order gauge `g`. -/
structure Change.IsCoboundaryOf (c : Change C) (g : Gauge C) : Prop where
  a_eq : ∀ X Y Z : C,
    g.m X Y ▷ Z ≫ (α_ X Y Z).hom + g.m (X ⊗ Y) Z ≫ (α_ X Y Z).hom + c.a X Y Z =
      (α_ X Y Z).hom ≫ X ◁ g.m Y Z + (α_ X Y Z).hom ≫ g.m X (Y ⊗ Z)
  l_eq : ∀ X : C, g.e ▷ X ≫ (λ_ X).hom + g.m (𝟙_ C) X ≫ (λ_ X).hom + c.l X = 0
  r_eq : ∀ X : C, X ◁ g.e ≫ (ρ_ X).hom + g.m X (𝟙_ C) ≫ (ρ_ X).hom + c.r X = 0

end CatLib.TensorCategory.Ocneanu

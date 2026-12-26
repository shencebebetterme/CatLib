/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.Unitary

@[expose] public section
/-! # Proper monoidal daggers -/

universe v u

namespace FurtherNotions

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

/-- The dagger of a `ℂ`-linear monoidal category is a **proper monoidal dagger** when `f† ≫ f = 0`
only for `f = 0`, the dagger of a tensor product of morphisms is the tensor product of their
daggers, and the associator and the unitors are unitary. -/
class IsProperMonoidalDagger (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] : Prop where
  eq_zero_of_dagger_comp_self {X Y : C} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0
  dagger_tensorHom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator (X Y Z : C) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor (X : C) : dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor (X : C) : dagger (ρ_ X).hom = (ρ_ X).inv

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- For a proper monoidal dagger `f ≫ f† = 0` only for `f = 0` as well. -/
theorem IsProperMonoidalDagger.eq_zero_of_comp_dagger_self [IsProperMonoidalDagger C] {X Y : C}
    (f : X ⟶ Y) (h : f ≫ dagger f = 0) : f = 0 :=
  (dagger_eq_zero_iff f).1 (eq_zero_of_dagger_comp_self (dagger f) (by rwa [dagger_dagger]))

end FurtherNotions

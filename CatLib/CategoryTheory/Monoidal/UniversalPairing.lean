/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.DualityOfRepresentable
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
/-! # Pairings which represent maps out of a tensor product -/

universe v v' u u'

namespace CategoryTheory

open Category Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A pairing `e : R ⊗ M ⟶ W` is universal if transposition along it is bijective on maps into
`R`. -/
def IsTransposeUniversal {R M W : C} (e : R ⊗ M ⟶ W) : Prop :=
  ∀ Z : C, Function.Bijective fun f : Z ⟶ R => f ▷ M ≫ e

/-- The pairing into `W` induced by a pairing into the unit. -/
def pairingAt {D M : C} (e : D ⊗ M ⟶ 𝟙_ C) (W : C) : (W ⊗ D) ⊗ M ⟶ W :=
  (α_ W D M).hom ≫ W ◁ e ≫ (ρ_ W).hom

/-- `pairingAt e` is natural. -/
@[reassoc]
lemma pairingAt_naturality {D M : C} (e : D ⊗ M ⟶ 𝟙_ C) {W W' : C} (g : W ⟶ W') :
    (g ▷ D) ▷ M ≫ pairingAt e W' = pairingAt e W ≫ g := by
  simp only [pairingAt, associator_naturality_left_assoc, ← whisker_exchange_assoc, assoc,
    rightUnitor_naturality]

section Functor

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

end Functor

section Five

variable [Preadditive C] [MonoidalPreadditive C] {M : C} {R₀ R₁ R₂ R₃ R₄ W₀ W₁ W₂ W₃ W₄ : C}

end Five

end CategoryTheory

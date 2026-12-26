/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.Centralizer

@[expose] public section
/-! # Centralizers as braided monoidal subcategories -/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

instance centralizer_isMonoidal (P : ObjectProperty C) : (centralizer P).IsMonoidal where
  prop_unit := centralizer_unit P
  prop_tensor _ _ h₁ h₂ := centralizer_tensor h₁ h₂

instance centralizer_isStableUnderRetracts (P : ObjectProperty C) :
    (centralizer P).IsStableUnderRetracts where
  of_retract r h := centralizer_of_retract r h

instance mugerCenter_isMonoidal : (mugerCenter C).IsMonoidal :=
  centralizer_isMonoidal ⊤

instance mugerCenter_isStableUnderRetracts : (mugerCenter C).IsStableUnderRetracts :=
  centralizer_isStableUnderRetracts ⊤

end TensorCat

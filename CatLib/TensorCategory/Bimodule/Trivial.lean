/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Bimodule.Ambient
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # Bimodules over the trivial algebra -/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Bimod.Trivial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right action of the trivial algebra on a bimodule is the right unitor. -/
theorem actRight_eq {B : Mon C} (M : Bimod B (Mon.trivial C)) : M.actRight = (ρ_ M.X).hom := by
  have h : ∀ a : M.X ⊗ 𝟙_ C ⟶ M.X, M.X ◁ 𝟙 (𝟙_ C) ≫ a = (ρ_ M.X).hom → a = (ρ_ M.X).hom := by
    intro a ha
    rwa [whiskerLeft_id, Category.id_comp] at ha
  exact h M.actRight M.actRight_one

end Bimod.Trivial

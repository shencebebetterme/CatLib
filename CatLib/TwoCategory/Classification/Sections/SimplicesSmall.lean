/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.Sections.Simplices
public import Mathlib.CategoryTheory.EssentiallySmall

@[expose] public section
open CatLib.SuperVectorSpaces (ParityGroup)
/-!
# The size of the category of simplices

The category of simplices of a superspace is locally small, and small if the superspace is.
-/

universe u t

open CategoryTheory Opposite CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification

instance (m n : SignedSimplex) : Finite (m ⟶ n : Type t) :=
  have : Finite ParityGroup.{t} := inferInstanceAs (Finite (ULift (ZMod 2)))
  inferInstanceAs (Finite ((Fin (m.of.len + 1) → ParityGroup.{t}) × (m.of ⟶ n.of)))

variable (X : (ActionSimplex BZTwo.{t}.X)ᵒᵖ ⥤ Type t)

theorem small_simplices (h : ∀ n, Small.{u} (X.obj n)) : Small.{u} (Simplices X) :=
  have (n : SignedSimplexᵒᵖ) : Small.{u} ((SignedSimplex.toAction.op ⋙ X).obj n) := h _
  small_of_injective (f := fun x : Simplices X => (⟨x.obj, x.val⟩ : Σ n, (SignedSimplex.toAction.op ⋙ X).obj n)) (by rintro ⟨x⟩ ⟨y⟩ h; cases h; rfl)

instance : LocallySmall.{u} (Simplices X) where
  hom_small x y := small_of_injective (β := y.1.unop ⟶ x.1.unop) (f := fun g => g.1.unop)
    fun _ _ h => Functor.Elements.hom_ext (Quiver.Hom.unop_inj h)

end CatLib.HigherCategory.MultifusionClassification

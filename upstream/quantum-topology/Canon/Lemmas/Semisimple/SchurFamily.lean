/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Semisimple.Completeness
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.Tactic.Abel

@[expose] public section
/-! # Direct summands of finite direct sums of objects with scalar endomorphisms -/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable {I : Type w} {X : I → C}

/-- A decomposed object is the vertex of a bilimit bicone over its summands. -/
theorem Decomposition.exists_bicone {Z : C} (D : Decomposition X Z) :
    ∃ b : Bicone (fun j : Fin D.n => X (D.idx j)), b.pt = Z ∧ Nonempty b.IsBilimit := by
  classical
  refine ⟨{ pt := Z, π := D.π, ι := D.ι, ι_π := fun j j' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ D.total⟩⟩
  by_cases h : j = j'
  · subst h
    simp [D.ι_π]
  · rw [dite_eq_right h, D.ι_π_ne j j' h]

end CategoryTheory.Semisimple

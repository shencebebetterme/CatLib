/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The dimension of a component of a bicategory.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.Presemisimple

@[expose] public section
open CatLib.TwoCategory (SimpleObject)
/-! # The dimension of a component -/

namespace CategoryTheory.Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  (k : Type*) [Field k] [∀ a b : C, Linear k (a ⟶ b)]

/-- The dimension of a component is `d` when the category of endomorphisms of every simple
object of the component has dimension `d`. -/
theorem componentDim_eq {c : SimpleComponents C} {d : k}
    (h : ∀ X : {X : C // SimpleObject X}, Quot.mk _ X = c → homDim k X.1 X.1 = d) :
    componentDim k c = d := by
  have hex : ∃ d : k, ∀ X : {X : C // SimpleObject X}, Quot.mk _ X = c → homDim k X.1 X.1 = d :=
    ⟨d, h⟩
  rw [componentDim, dite_eq_left hex]
  obtain ⟨X, rfl⟩ := Quot.exists_rep c
  exact (hex.choose_spec X rfl).symm.trans (h X rfl)

end CategoryTheory.Bicategory

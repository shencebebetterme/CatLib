/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:01:03 +08:00
-/
module

public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.Order.Hom.Basic

/-! # Descending monotone invariants to a thin skeleton -/

@[expose] public section
namespace CategoryTheory.ThinSkeleton
variable {C : Type*} [Category* C] {α : Type*} [PartialOrder α]
    (f : C → α) (h : ∀ {X Y}, (X ⟶ Y) → f X ≤ f Y)

/-- An object invariant that increases along morphisms is well defined
on isomorphism classes and monotone for the existence-of-maps order. -/
def orderHom (h : ∀ {X Y}, (X ⟶ Y) → f X ≤ f Y) : ThinSkeleton C →o α where
  toFun := Quotient.lift f (by
    rintro _ _ ⟨e⟩
    exact (h e.hom).antisymm (h e.inv))
  monotone' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    rintro X Y ⟨u⟩
    exact h u

@[simp] theorem orderHom_mk (X : C) : orderHom f h (mk X) = f X := rfl

end CategoryTheory.ThinSkeleton

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:03:55 +08:00
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-! # Zero objects in product categories -/

@[expose] public section
namespace CategoryTheory.Limits

open scoped CategoryTheory.Prod

/-- A zero object in a product determines a zero object in each factor.
The factors need no additive structure or chosen zero objects. -/
theorem IsZero.factors {A B : Type*} [Category* A] [Category* B]
    {X : A} {Y : B} (h : IsZero (X,Y)) : IsZero X ∧ IsZero Y := by
  constructor
  · refine ⟨fun Z => ⟨⟨⟨(h.to_ (Z,Y)).1⟩, fun f => ?_⟩⟩,
      fun Z => ⟨⟨⟨(h.from_ (Z,Y)).1⟩, fun f => ?_⟩⟩⟩
    · exact congrArg (fun t => t.1) (h.eq_of_src (f ×ₘ 𝟙 Y) (h.to_ (Z,Y)))
    · exact congrArg (fun t => t.1) (h.eq_of_tgt (f ×ₘ 𝟙 Y) (h.from_ (Z,Y)))
  · refine ⟨fun Z => ⟨⟨⟨(h.to_ (X,Z)).2⟩, fun f => ?_⟩⟩,
      fun Z => ⟨⟨⟨(h.from_ (X,Z)).2⟩, fun f => ?_⟩⟩⟩
    · exact congrArg (fun t => t.2) (h.eq_of_src (𝟙 X ×ₘ f) (h.to_ (X,Z)))
    · exact congrArg (fun t => t.2) (h.eq_of_tgt (𝟙 X ×ₘ f) (h.from_ (X,Z)))

end CategoryTheory.Limits

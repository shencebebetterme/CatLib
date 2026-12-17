/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:58:06 +08:00
-/
module

public import CatLib.TwoCategory.Prefusion
public import CatLib.TwoCategory.Structural.Dimension.Basic

/-! # Dimension of a finite presemisimple 2-category

The finite list of simple representatives suffices to form the sum in
Douglas–Reutter, Definition 1.2.28. A simple unit witnesses a nonempty
component set, so the vertex normalization in Definition 3.3.12 is defined
without completeness under condensation or arbitrary finite sums of objects.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory

variable (k : Type*) [Field k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- Every component contains one of the finitely many simple representatives. -/
instance (priority := low) FinitePresemisimple.finiteComponents
    [FinitePresemisimple k B] : Finite (Components k B) :=
  (FinitePresemisimple.finiteSimples (k := k)).finiteComponents k

variable {k B} [IsAlgClosed k] [CharZero k] [Bicategory.Strict B]
    {G : Gray.MonoidStructure B}

/-- The simple tensor unit gives a summand of `dimension k B`. -/
theorem Gray.IsPrefusion.dimension_ne_zero (h : Gray.IsPrefusion k G) :
    letI := h.finite
    dimension k B ≠ 0 := by
  let := h.finite
  let := h.simple
  let : Nonempty (Components k B) := ⟨componentOf k G.unit⟩
  exact TwoCategory.dimension_ne_zero k B

end CatLib.TwoCategory

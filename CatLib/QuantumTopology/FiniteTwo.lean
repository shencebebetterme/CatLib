/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:29:15 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.Presemisimple.SimpleIdentity
public import CatLib.TwoCategory.Generator
public import CatLib.TwoCategory.Condensation.Splitting
public import CatLib.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory

/-! # Finite semisimple 2-categories and splitting separable monads

The classification theorem and the decomposition formulation use
the same finite direct sums. A splitting of the corresponding condensation
supplies the unital separable monad splitting.
-/

public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : Type*} [Bicategory B]

/-- Unital separable monads split by the original condensation, with
a section of the counit. -/
theorem IsCondensationComplete.separableMonadsSplit (h : IsCondensationComplete B) :
    SeparableMonadsSplit B := by
  intro X p m hp
  exact (h.separable_iff_splits p).mp hp

variable [∀ X Y : B, Abelian (X ⟶ Y)]

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The original finite list of simple objects covers all equivalence
classes. No choice of a skeleton of the 2-category is needed. -/
theorem FiniteSemisimple.isFiniteSemisimpleTwoCategory [FiniteSemisimple k B] :
    letI := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
    IsFiniteSemisimpleTwoCategory B k := by
  let := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
  have c := FiniteSemisimple.complete (k := k) (B := B)
  exact ⟨LocallyFiniteSemisimple.homSemisimple (k := k), inferInstance,
    c.1, IsCondensationComplete.separableMonadsSplit c.2,
    SimpleObjectClass.finite (FinitePresemisimple.finiteSimples (k := k))⟩

end CatLib.TwoCategory

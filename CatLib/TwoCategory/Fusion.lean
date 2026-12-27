/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:20:03 +08:00
-/
module

public import CatLib.TwoCategory.Gray.TensorActions
public import CatLib.TwoCategory.Omega

/-! # Semistrict multifusion and fusion 2-categories

The two products have different roles. Horizontal composition tensors
loops, while the cubical tensor pseudofunctor supplies their braiding.
We use the strict-unit Gray monoid convention, with both object duals.
-/

@[expose] public section
open CategoryTheory in
/-- The two actions are additive and linear on each hom category. -/
structure CategoryTheory.Bicategory.TensorActions.IsLinear
    (k : Type*) [Field k] {B : Type*} [Bicategory B] [Bicategory.Strict B]
    [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    (M : Bicategory.TensorActions B) : Prop where
  left_add (A X Y : B) : ((M.actLeft A).map X Y).Additive
  right_add (A X Y : B) : ((M.actRight A).map X Y).Additive
  left_linear (A X Y : B) : ((M.actLeft A).map X Y).Linear k
  right_linear (A X Y : B) : ((M.actRight A).map X Y).Linear k

namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory Bicategory.Prod
variable {B : Type*} [Bicategory B] [Bicategory.Strict B]

/-- The functor on 1- and 2-cells given by tensoring on the left by `X`. -/
def leftTensor (G : MonoidStructure B) (X : B) :=
  (sectR X B).toPseudofunctor.comp G.tensor

/-- The functor on 1- and 2-cells given by tensoring on the right by `X`. -/
def rightTensor (G : MonoidStructure B) (X : B) :=
  (sectL B X).toPseudofunctor.comp G.tensor

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- Tensoring by an object is additive and linear on all hom categories. -/
abbrev TensorLinear (G : MonoidStructure B) : Prop := G.actions.IsLinear k

namespace TensorLinear
variable {k} {G : MonoidStructure B} (h : TensorLinear k G)

-- Expose the instances on the cubical pseudofunctors themselves. Typeclass
-- search does not unfold the construction of the strict tensor actions.
include h

theorem left_add (A X Y : B) : ((leftTensor G A).mapFunctor X Y).Additive :=
  TensorActions.IsLinear.left_add h A X Y

theorem left_linear (A X Y : B) : ((leftTensor G A).mapFunctor X Y).Linear k :=
  TensorActions.IsLinear.left_linear h A X Y

theorem right_add (A X Y : B) : ((rightTensor G A).mapFunctor X Y).Additive :=
  TensorActions.IsLinear.right_add h A X Y

theorem right_linear (A X Y : B) : ((rightTensor G A).mapFunctor X Y).Linear k :=
  TensorActions.IsLinear.right_linear h A X Y

end TensorLinear

/-- A finite semisimple 2-category with a linear cubical tensor, strict
unit and associativity, and both left and right object duals. -/
structure IsMultifusion (G : MonoidStructure B) : Prop where
  finite : FiniteSemisimple k B
  linear : TensorLinear k G
  rigid : G.HasDuals

/-- A semistrict multifusion 2-category is fusion if the identity
1-cell of its tensor unit is simple. -/
structure IsFusion (G : MonoidStructure B) : Prop extends IsMultifusion k G where
  simple : SimpleObject G.unit

variable {k} {G : MonoidStructure B}

/-- The category of loops at the unit is multifusion, irrespective
of the number of simple summands of the unit. -/
theorem IsMultifusion.omega (h : IsMultifusion k G) :
    letI := h.finite
    letI := endRigid G.unit
    IsMultifusionCategory k (EndMonoidal G.unit) := by
  let := h.finite
  exact end_isMultifusion k G.unit

/-- Eckmann–Hilton for a fusion 2-category. The displayed braiding comes
from interchange and the fusion category uses the same horizontal tensor. -/
theorem IsFusion.omega [IsAlgClosed k] (h : IsFusion k G) :
    letI := h.finite
    letI := endRigid G.unit
    letI := G.braided
    IsFusionCategory k (EndMonoidal G.unit) ∧
      ∀ f g : EndMonoidal G.unit, BraidedCategory.braiding f g = G.unitTensor.crossing f g := by
  let := h.finite
  let := h.simple
  exact ⟨end_isFusion k _, fun f g => G.unitTensor.braiding_eq f g⟩

/-- For connected fusion 2-categories the tensor unit generates by sums
and 2-condensations, the generation step in reconstruction from loops. -/
theorem IsFusion.unit_generates (h : IsFusion k G) (c : Connected B) :
    Generates G.unit := by
  let := h.finite
  let := h.simple
  exact simple_generates k c _

end CatLib.TwoCategory.Gray

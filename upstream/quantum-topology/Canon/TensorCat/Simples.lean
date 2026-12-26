/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Isomorphism classes of simple objects, rank and fusion multiplicities.
-/
public import Canon.Lemmas.TensorCat.SimpleUnit
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
/-! # Simple objects up to isomorphism -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Classes

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- Two simple objects are related when they are isomorphic. -/
def simpleSetoid : Setoid {X : C // Simple X} where
  r X Y := Nonempty (X.1 ≅ Y.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- `O(C)`, the set of isomorphism classes of simple objects of `C`: the quotient of the
simple objects by the relation of being isomorphic.

See more: egno-tensor-categories p.26 -/
def SimpleClass : Type u :=
  Quotient (simpleSetoid C)

/-- The rank of `C`: the number of isomorphism classes of simple objects.

Convention: the rank is `0` when there are infinitely many classes.

See more: rowell-stong-wang-classification-mtc p.1 ; rowell-wang-math-tqc p.10 -/
noncomputable def rank : ℕ :=
  Nat.card (SimpleClass C)

end Classes

namespace SimpleClass

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The isomorphism class `[X]` in `O(C)` of a simple object `X`.

See more: egno-tensor-categories p.26 -/
def mk (X : C) [h : Simple X] : SimpleClass C :=
  Quotient.mk (simpleSetoid C) ⟨X, h⟩

/-- A chosen simple object in the given isomorphism class; any two choices are
isomorphic.

Convention: the representative of a class is an arbitrary object of the class; the restriction `X_0 = 𝟙`, on which sources differ, is dropped: the representative of the class of the unit object is isomorphic to `𝟙`, not required to be equal to it.

See more: rowell-wang-math-tqc p.10 -/
noncomputable def out (a : SimpleClass C) : C :=
  (Quotient.out a).1

instance simple_out (a : SimpleClass C) : Simple a.out :=
  (Quotient.out a).2

end

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

end Tensor

end SimpleClass

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

end Fusion

end TensorCat

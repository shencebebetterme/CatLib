/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Semisimple objects as finite direct sums of simple objects.
-/
public import Canon.Lemmas.TensorCat.SimpleBicone
public import Canon.TensorCat.Basic

@[expose] public section
/-! # Semisimple objects and finite direct sums of simple objects -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The point of a bilimit bicone over a finite family of simple objects, and every object
isomorphic to it, is semisimple. -/
theorem IsSemisimpleObject.of_bicone [HasZeroMorphisms C] {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    IsSemisimpleObject X :=
  h

/-- A semisimple object is isomorphic to the point of a bilimit bicone over a family of simple
objects indexed by some `Fin n`. -/
theorem IsSemisimpleObject.exists_bicone [HasZeroMorphisms C] {X : C}
    (h : IsSemisimpleObject X) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  h

section Linear

variable [Preadditive C] (k : Type w) [Field k] [Linear k C]

/-- In a semisimple category every object is a direct sum of finitely many simple objects.
This is the form used in a category that is also locally finite over a field `k`. -/
theorem exists_bicone_simple [IsLocallyFinite k C] [IsSemisimple C] (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  IsSemisimple.isSemisimpleObject X

end Linear

end TensorCat

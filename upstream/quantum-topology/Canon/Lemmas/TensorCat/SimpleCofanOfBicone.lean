/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite direct sums of simple objects are coproducts of simple objects.
-/
public import Canon.Lemmas.TensorCat.CoproductFinite
public import Canon.Lemmas.TensorCat.SemisimpleIndex

@[expose] public section
/-!
# From a finite biproduct of simple objects to a coproduct of simple objects

* `TensorCat.exists_cofan_simple_of_exists_bicone`: an object that is isomorphic to the point
  of a bilimit bicone over a family of simple objects indexed by some `Fin n` is isomorphic to
  the point of a colimit cofan over a family of simple objects indexed by a type of the
  universe of the morphisms.

The statement uses Mathlib only.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A finite direct sum of simple objects, given as a bilimit bicone, is a coproduct of a
family of simple objects indexed by a type of the universe of the morphisms. -/
theorem exists_cofan_simple_of_exists_bicone {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ (ι : Type v) (S : ι → C) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨c, ⟨hc⟩, ⟨e'⟩⟩ := exists_cofan_of_bicone.{0} b hb
  exact exists_cofan_simple_of_isColimit hc (fun i => hS i.down) (e ≪≫ e')

end TensorCat

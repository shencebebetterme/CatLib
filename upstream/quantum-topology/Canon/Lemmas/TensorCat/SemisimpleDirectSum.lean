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

/-- If `X` is a biproduct of `Y` and `Z` (in the form of a binary bicone that is a bilimit)
and `Y`, `Z` are semisimple, then `X` is semisimple: the two families of simple summands,
taken together, have `X` as direct sum. -/
theorem IsSemisimpleObject.of_binaryBicone [Preadditive C] {Y Z : C}
    (c : BinaryBicone Y Z) (hc : c.IsBilimit) (hY : IsSemisimpleObject Y)
    (hZ : IsSemisimpleObject Z) : IsSemisimpleObject c.pt :=
  exists_bicone_of_binaryBicone (fun S => Simple S) c hc hY hZ

/-- A semisimple object that is not a zero object has a simple direct summand: a simple
object `S` with morphisms `i : S ⟶ X` and `p : X ⟶ S` such that `i ≫ p = 𝟙 S`. -/
theorem IsSemisimpleObject.exists_simple_retract [HasZeroMorphisms C] {X : C}
    (h : IsSemisimpleObject X) (hX : ¬ IsZero X) :
    ∃ (S : C) (_ : Simple S) (i : S ⟶ X) (p : X ⟶ S), i ≫ p = 𝟙 S := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  rcases n with _ | n
  · refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) hX
    have h0 : 𝟙 b.pt = 0 := hb.isColimit.hom_ext fun ⟨i⟩ => i.elim0
    rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, comp_zero, zero_comp]
  · exact ⟨S 0, hS 0, b.ι 0 ≫ e.inv, e.hom ≫ b.π 0, by simp⟩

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

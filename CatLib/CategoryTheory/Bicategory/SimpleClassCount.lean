/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Biequivalence
/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
public import CatLib.TwoCategory.Gray.Spherical

@[expose] public section
open CatLib.TwoCategory (SimpleObject)
/-! # Counting the classes of simple objects in a component -/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- An equivalence of objects of a bicategory has an inverse equivalence. -/
theorem nonempty_equivalence_symm {a b : B} (h : Nonempty (Bicategory.Equivalence a b)) :
    Nonempty (Bicategory.Equivalence b a) :=
  h.map CatLib.TwoCategory.reverse

/-- Two equivalences of objects of a bicategory have a composite equivalence. -/
theorem nonempty_equivalence_trans {a b c : B} (h : Nonempty (Bicategory.Equivalence a b))
    (h' : Nonempty (Bicategory.Equivalence b c)) : Nonempty (Bicategory.Equivalence a c) := by
  exact ⟨CatLib.TwoCategory.chain h.some h'.some⟩

/-- Equivalence of objects, pulled back along a map into a bicategory, is an equivalence
relation. -/
theorem equivalence_nonempty_equivalence {ι : Type*} (F : ι → B) :
    _root_.Equivalence fun X Y : ι => Nonempty (Bicategory.Equivalence (F X) (F Y)) :=
  ⟨fun X => ⟨Bicategory.Equivalence.id (F X)⟩, nonempty_equivalence_symm,
    nonempty_equivalence_trans⟩

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- In a complete family of pairwise inequivalent simple objects, `n(A)` members lie in the
component of `A`. -/
theorem numSimpleClassesInComponent_eq_card {ι : Type*} [Fintype ι]
    (s : ι → {X : B // SimpleObject X})
    (hinj : ∀ i j, Nonempty (Bicategory.Equivalence (s i).1 (s j).1) → i = j)
    (hsurj : ∀ X : {X : B // SimpleObject X}, ∃ i, Nonempty (Bicategory.Equivalence X.1 (s i).1))
    (hcomp : ∀ {X Y : {X : B // SimpleObject X}}, Nonempty (Bicategory.Equivalence X.1 Y.1) →
      (Quot.mk SameComponent X : SimpleComponents B) = Quot.mk _ Y)
    [DecidableEq (SimpleComponents B)] (A : {X : B // SimpleObject X}) :
    numSimpleClassesInComponent A = (Finset.univ.filter fun j =>
      (Quot.mk SameComponent (s j) : SimpleComponents B) = Quot.mk _ A).card := by
  rw [numSimpleClassesInComponent, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective
    (fun j : {j // (Quot.mk SameComponent (s j) : SimpleComponents B) = Quot.mk _ A} =>
      Quot.mk _ ⟨s j.1, j.2⟩) ⟨?_, ?_⟩).symm
  · intro j l hjl
    exact Subtype.ext (hinj _ _
      ((equivalence_nonempty_equivalence
        (fun Y : {Y : {X : B // SimpleObject X} //
          (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ A} => Y.1.1)).eqvGen_iff.1
            (Quot.eqvGen_exact hjl)))
  · intro q
    induction q using Quot.ind with
    | mk Y =>
      obtain ⟨j, hj⟩ := hsurj Y.1
      exact ⟨⟨j, (hcomp hj).symm.trans Y.2⟩, Quot.sound (nonempty_equivalence_symm hj)⟩

end CategoryTheory.Bicategory

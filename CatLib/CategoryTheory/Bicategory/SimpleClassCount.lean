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

open CatLib.TwoCategory (SimpleObjectClass)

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
  rw [numSimpleClassesInComponent, SimpleObjectClass.countInComponent,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let e := SimpleObjectClass.equivOfRepresentatives (fun i => (s i).val)
    (fun i => (s i).property) hinj fun X hX => hsurj ⟨X,hX⟩
  apply Eq.symm
  apply Nat.card_congr
  refine e.subtypeEquiv fun i => ?_
  let := (s i).property
  have hi : (e i).componentOfClass = Quot.mk SameComponent (s i) :=
    hcomp ((SimpleObjectClass.of_eq_iff _ _).mp ((e i).of_obj))
  rw [hi]

end CategoryTheory.Bicategory

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Components
public import CatLib.TwoCategory.SimpleObjectClass
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Simple object classes in a connected component

Use the quotient by nonzero arrows before imposing any local semisimplicity
hypothesis. When the relation is already transitive, this quotient is
definitionally the quotient by the component setoid.
-/

@[expose] public section
noncomputable section
open CategoryTheory Bicategory
open CatLib.TwoCategory (SimpleObject)
namespace CategoryTheory.Bicategory
variable {C : Type*} [Bicategory C] [∀ X Y : C, Preadditive (X ⟶ Y)]

/-- Two simple objects `X` and `Y` lie in the same component when there is a non-zero 1-morphism
from `X` to `Y`, that is, when the category of 1-morphisms from `X` to `Y` is not a zero
category.  In a presemisimple 2-category this is an equivalence relation.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.18 -/
abbrev SameComponent (X Y : {X : C // SimpleObject X}) : Prop :=
  CatLib.TwoCategory.Linked X.1 Y.1

variable (C) in
/-- The set `π₀ C` of components of a presemisimple 2-category `C`: the simple objects, two of
them being identified when they lie in the same component.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.18 -/
abbrev SimpleComponents : Type _ := Quot (SameComponent (C := C))

/-- Equivalent simple objects lie in one component. -/
theorem simpleComponents_mk_eq_of_equivalence [CatLib.TwoCategory.LocallyAdditive C] {X Y : {X : C // SimpleObject X}}
    (he : Nonempty (Bicategory.Equivalence X.1 Y.1)) :
    (Quot.mk SameComponent X : SimpleComponents C) = Quot.mk _ Y := by
  obtain ⟨e⟩ := he
  have := X.property
  refine Quot.sound ⟨e.hom, fun hz => Simple.not_isZero (𝟙 X.val) ?_⟩
  exact (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerRight e.inv hz).of_iso e.unit

end CategoryTheory.Bicategory

namespace CatLib.TwoCategory.SimpleObjectClass
variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]

/-- The component of an object class. -/
def componentOfClass (q : SimpleObjectClass B) : SimpleComponents B :=
  Quot.mk SameComponent ⟨q.obj, q.simple⟩

/-- Number of classes above a given component. -/
def countInComponent (c : SimpleComponents B) : ℕ :=
  Nat.card {q : SimpleObjectClass B // q.componentOfClass = c}

variable [LocallyAdditive B]

theorem componentOfClass_of (X : B) [s : SimpleObject X] :
    (of X).componentOfClass = Quot.mk SameComponent ⟨X,s⟩ :=
  simpleComponents_mk_eq_of_equivalence ((of_eq_iff _ _).mp (of_obj (of X)))

theorem component_surjective : Function.Surjective (componentOfClass (B := B)) := by
  intro q
  induction q using Quot.inductionOn with
  | _ X => exact ⟨of X.val (s := X.property), componentOfClass_of X.val (s := X.property)⟩

theorem finite_components (h : Finite (SimpleObjectClass B)) :
    Finite (SimpleComponents B) :=
  Finite.of_surjective _ component_surjective

/-- A permutation of simple objects preserving both equivalences and
components induces a bijection on each corresponding fibre. -/
theorem countInComponent_congr
    (e : {X : B // SimpleObject X} ≃ {X : B // SimpleObject X})
    (he : ∀ X Y, Nonempty (Bicategory.Equivalence X.val Y.val) ↔
      Nonempty (Bicategory.Equivalence (e X).val (e Y).val))
    (hc : ∀ X Y, (Quot.mk SameComponent (e X) : SimpleComponents B) =
      Quot.mk _ (e Y) ↔ Quot.mk SameComponent X = Quot.mk _ Y)
    (A : {X : B // SimpleObject X}) :
    countInComponent (Quot.mk SameComponent (e A)) = countInComponent (Quot.mk _ A) := by
  let r := objectEquivalenceSetoid fun X : {X : B // SimpleObject X} => X.val
  let σ : SimpleObjectClass B ≃ SimpleObjectClass B := Quotient.congr (ra := r) (rb := r) e he
  apply Eq.symm
  apply Nat.card_congr
  refine σ.subtypeEquiv fun q => ?_
  let X : {X : B // SimpleObject X} := ⟨q.obj, q.simple⟩
  have hx : σ q = of (e X).val (s := (e X).property) :=
    congrArg σ (of_obj q).symm
  rw [hx, componentOfClass_of, hc]
  rfl

end CatLib.TwoCategory.SimpleObjectClass

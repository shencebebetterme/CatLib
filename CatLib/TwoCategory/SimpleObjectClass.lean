/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 09:12:06 +08:00
-/
module

public import CatLib.TwoCategory.SimpleObject
public import Mathlib.Data.Fintype.EquivFin

/-! # Simple objects up to adjoint equivalence

The class of a simple object is both an edge colour for the four-dimensional
state sum and an index for the sum of simple generators. Object equivalence
is already transitive, so equality of classes gives an actual equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
variable {B : Type*} [Bicategory B]

/-- Adjoint equivalence on a family of objects of a bicategory. -/
def objectEquivalenceSetoid {ι : Type*} (D : ι → B) : Setoid ι where
  r X Y := Nonempty (Bicategory.Equivalence (D X) (D Y))
  iseqv := ⟨fun X => ⟨Bicategory.Equivalence.id (D X)⟩,
    fun h => h.map reverse, fun h g => ⟨chain h.some g.some⟩⟩

variable [∀ X Y : B, Limits.HasZeroMorphisms (X ⟶ Y)]

/-- Simple objects up to equivalence, with no finiteness assumption. -/
def SimpleObjectClass (B : Type*) [Bicategory B]
    [∀ X Y : B, Limits.HasZeroMorphisms (X ⟶ Y)] :=
  Quotient (objectEquivalenceSetoid fun X : {X : B // SimpleObject X} => X.val)

namespace SimpleObjectClass

/-- The class of a simple object. -/
def of (X : B) [s : SimpleObject X] : SimpleObjectClass B :=
  Quotient.mk (objectEquivalenceSetoid fun X : {X : B // SimpleObject X} => X.val) ⟨X, s⟩

/-- A representative of the class. -/
def obj (q : SimpleObjectClass B) : B :=
  (Quotient.out (s := objectEquivalenceSetoid fun X : {X : B // SimpleObject X} => X.val) q).val

instance simple (q : SimpleObjectClass B) : SimpleObject q.obj :=
  (Quotient.out (s := objectEquivalenceSetoid fun X : {X : B // SimpleObject X} => X.val) q).property

@[simp] theorem of_obj (q : SimpleObjectClass B) : of q.obj = q :=
  Quotient.out_eq (s := objectEquivalenceSetoid fun X : {X : B // SimpleObject X} => X.val) q

theorem of_eq_iff (X Y : B) [SimpleObject X] [SimpleObject Y] :
    of X = of Y ↔ Nonempty (Bicategory.Equivalence X Y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem existsUnique_in_range (X : B) (hX : SimpleObject X) :
    ∃! Y : B, Y ∈ Set.range (obj (B := B)) ∧ Nonempty (Bicategory.Equivalence X Y) := by
  refine ⟨(of X).obj, ⟨⟨_, rfl⟩, (of_eq_iff _ _).mp (of_obj _).symm⟩, ?_⟩
  rintro _ ⟨⟨q, rfl⟩, h⟩
  exact congrArg obj ((of_obj q).symm.trans ((of_eq_iff _ _).mpr h).symm)

/-- A set of representatives is finite as soon as the class space is. -/
theorem finite_of_representatives [Finite (SimpleObjectClass B)] {A : Set B}
    (simple : ∀ {X}, X ∈ A → SimpleObject X)
    (unique : ∀ X, SimpleObject X → ∃! Y, Y ∈ A ∧ Nonempty (Bicategory.Equivalence X Y)) :
    A.Finite := by
  let u : A → SimpleObjectClass B := fun X => of X.val (s := simple X.property)
  have inj : Function.Injective u := by
    intro X Y e
    let := simple X.property
    let := simple Y.property
    exact Subtype.ext ((unique X.val inferInstance).unique
      ⟨X.property, ⟨Bicategory.Equivalence.id _⟩⟩ ⟨Y.property, (of_eq_iff _ _).mp e⟩)
  exact Set.finite_coe_iff.mp (Finite.of_injective u inj)

/-- Any complete family without repetitions enumerates the same classes. -/
def equivOfRepresentatives {ι : Type*} (D : ι → B) (h : ∀ i, SimpleObject (D i))
    (inj : ∀ i j, Nonempty (Bicategory.Equivalence (D i) (D j)) → i = j)
    (surj : ∀ X, SimpleObject X → ∃ i, Nonempty (Bicategory.Equivalence X (D i))) :
    ι ≃ SimpleObjectClass B :=
  letI := h
  Equiv.ofBijective (fun i => of (D i)) ⟨fun {i j} e => inj i j ((of_eq_iff _ _).mp e),
    fun q => by
      obtain ⟨i, e⟩ := surj q.obj inferInstance
      exact ⟨i, ((of_eq_iff _ _).mpr e).symm.trans (of_obj q)⟩⟩

theorem finite (fin : FiniteSimpleObjects B) : Finite (SimpleObjectClass B) := by
  obtain ⟨n, r, h, s⟩ := fin
  let _ := h
  apply Finite.of_surjective (fun i => of (r i))
  intro x
  obtain ⟨i, e⟩ := s x.obj inferInstance
  exact ⟨i, ((of_eq_iff _ _).2 e).trans (of_obj x)⟩

/-- The quotient and the finite list formulations of finiteness agree. -/
theorem finite_iff : Finite (SimpleObjectClass B) ↔ FiniteSimpleObjects B := by
  refine ⟨fun fin => ?_, finite⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleObjectClass B)
  refine ⟨n, fun i => (e.symm i).obj, fun _ => inferInstance, fun X hX => ?_⟩
  exact ⟨e (of X), (of_eq_iff _ _).mp (by simp)⟩

end SimpleObjectClass
end CatLib.TwoCategory

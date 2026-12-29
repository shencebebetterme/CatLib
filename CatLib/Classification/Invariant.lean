/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:13:09 +08:00
-/
module

public import CatLib.Classification.FiniteRepresentatives
public import Mathlib.Order.Setoid.Basic

/-! # Classification by a complete invariant

An invariant classifies objects up to a given equivalence relation when
its values are exactly the allowed labels and equality of values detects
the relation. This gives uniqueness up to equivalence on objects, literal
uniqueness on the quotient, and a choice of representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- The labels of `f` are exactly those satisfying `P`, and distinguish
the equivalence classes of `s`. -/
structure ClassifiedBy {X I : Type*} (s : Setoid X) (f : X → I) (P : I → Prop) : Prop where
  exists_iff (i : I) : P i ↔ ∃ x, f x = i
  equiv_iff (x y : X) : s.r x y ↔ f x = f y

namespace ClassifiedBy
variable {X I : Type*} {s : Setoid X} {f : X → I} {P : I → Prop}
    (h : ClassifiedBy s f P)

include h in
theorem allowed (x : X) : P (f x) :=
  (h.exists_iff _).mpr ⟨x,rfl⟩

include h in
theorem unique {x y : X} {i : I} (a : f x = i) (b : f y = i) : s.r x y :=
  (h.equiv_iff x y).mpr (a.trans b.symm)

include h in
theorem exists_unique_iff (i : I) :
    P i ↔ ∃ x, f x = i ∧ ∀ y, f y = i → s.r y x := by
  rw [h.exists_iff]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,hx,fun _ hy => h.unique hy hx⟩,fun ⟨x,hx,_⟩ => ⟨x,hx⟩⟩

/-- The invariant identifies the actual quotient with the subtype of
allowed labels, without choosing representatives to define the forward map. -/
def classesEquiv : Quotient s ≃ {i // P i} :=
  ((Quotient.congr (Equiv.refl X) (fun x y => h.equiv_iff x y)) : Quotient s ≃ Quotient (Setoid.ker f)).trans
    ((Setoid.quotientKerEquivRange f).trans (Equiv.subtypeEquivRight (fun i => (h.exists_iff i).symm)))

@[simp] theorem classesEquiv_mk (x : X) :
    h.classesEquiv (Quotient.mk s x) = ⟨f x,h.allowed x⟩ := rfl

include h in
theorem classOf_eq_iff (x y : X) :
    Quotient.mk s x = Quotient.mk s y ↔ f x = f y :=
  Quotient.eq.trans (h.equiv_iff _ _)

/-- With the original, unbundled labels, existence and uniqueness of
a class together characterize admissibility. -/
theorem existsUnique_class_iff (i : I) :
    P i ↔ ∃! q : Quotient s, (h.classesEquiv q).val = i := by
  constructor
  · intro a
    exact ⟨h.classesEquiv.symm ⟨i,a⟩,congrArg Subtype.val (h.classesEquiv.apply_symm_apply _),
      fun _ e => h.classesEquiv.eq_symm_apply.mpr (Subtype.ext e)⟩
  · rintro ⟨q,rfl,_⟩
    exact (h.classesEquiv q).property

/-- An object realizing a prescribed admissible label. -/
def representative (i : {i // P i}) : X := (h.classesEquiv.symm i).out

@[simp] theorem classOf_representative (i : {i // P i}) :
    Quotient.mk s (h.representative i) = h.classesEquiv.symm i := Quotient.out_eq _

theorem label_representative (i : {i // P i}) :
    f (h.representative i) = i.val :=
  congrArg Subtype.val (h.classesEquiv.eq_symm_apply.mp (h.classOf_representative i))

theorem equiv_representative_iff (x : X) (i : {i // P i}) :
    s.r x (h.representative i) ↔ f x = i.val := by
  rw [h.equiv_iff,h.label_representative]

include h in
theorem finite_representatives [Finite {i // P i}] :
    ∃ T : Finset X, ∀ x, ∃ y ∈ T, s.r y x :=
  (finite_quotient_iff_finite_representatives s).mp (Finite.of_equiv _ h.classesEquiv.symm)

end ClassifiedBy
end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:12:21 +08:00
-/
module

public import CatLib.Classification.Invariant

/-! # Equivalence classes from a list of models

A list containing exactly one model in each class gives a complete invariant.
A condition readable on the labels then cuts out a subfamily on representatives
as well as a subtype on the classifying set.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClassifiedBy

variable {X I : Type*} {s : Setoid X} {f : X → I}

/-- Existence and uniqueness relative to explicit models classify the objects. -/
theorem ofModels (m : I → X) (h : ∀ x, ∃! i, s.r (m i) x) :
    ClassifiedBy s (fun x => (h x).choose) (fun _ => True) where
  exists_iff i := iff_of_true trivial
    ⟨m i,((h (m i)).choose_spec.2 i (s.refl _)).symm⟩
  equiv_iff x y := by
    have hx := (h x).choose_spec.1
    have hy := (h y).choose_spec.1
    exact ⟨fun e => (h y).choose_spec.2 _ (s.trans hx e), fun e =>
      s.trans (s.symm hx) (by rw [e]; exact hy)⟩

/-- When each label has a distinct value in a common codomain and every
value is realized, the labels classify equality of those values. -/
theorem ofValues {Y : Type*} {g : X → Y} {v : I → Y}
    (hv : Function.Injective v) (e : ∀ x, v (f x) = g x)
    (r : ∀ i, ∃ x, g x = v i) :
    ClassifiedBy (Setoid.ker g) f (fun _ => True) where
  exists_iff i := by
    obtain ⟨x,h⟩ := r i
    exact iff_of_true trivial ⟨x,hv ((e x).trans h)⟩
  equiv_iff x y := by
    rw [Setoid.ker_def,← hv.eq_iff,e,e]

/-- Equivalence to the entire set of labels when every label occurs. -/
def labelsEquiv (h : ClassifiedBy s f (fun _ => True)) : Quotient s ≃ I :=
  h.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => trivial)

@[simp] theorem labelsEquiv_mk (h : ClassifiedBy s f (fun _ => True)) (x : X) :
    h.labelsEquiv (Quotient.mk s x) = f x := rfl

/-- Restrict a classification by a property detected on its labels. -/
theorem subfamily (h : ClassifiedBy s f (fun _ => True)) {W : X → Prop} {P : I → Prop}
    (w : ∀ x, W x ↔ P (f x)) :
    ClassifiedBy (s.comap (fun x : Subtype W => x.val)) (fun x => f x.val) P where
  exists_iff i := by
    constructor
    · intro hi
      obtain ⟨x,rfl⟩ := (h.exists_iff i).mp trivial
      exact ⟨⟨x,(w x).mpr hi⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact (w x.val).mp x.property
  equiv_iff x y := h.equiv_iff x.val y.val

end CatLib.ClassifiedBy

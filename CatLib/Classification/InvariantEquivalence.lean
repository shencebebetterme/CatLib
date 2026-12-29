/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:52:51 +08:00
-/
module

public import CatLib.Classification.Invariant

/-! # Reading a complete invariant off an equivalence of classes -/

@[expose] public section
namespace CatLib.ClassifiedBy

variable {X I : Type*} {s : Setoid X} {f : X → I} {P : I → Prop}

/-- A bijection on classes gives the classification of representatives
as soon as its value on each representative is known. -/
theorem ofEquiv (e : Quotient s ≃ {i // P i}) (w : ∀ x, (e (Quotient.mk s x)).val = f x) :
    ClassifiedBy s f P where
  exists_iff i := by
    constructor
    · intro hi
      refine ⟨(e.symm ⟨i,hi⟩).out,?_⟩
      rw [← w, Quotient.out_eq, Equiv.apply_symm_apply]
    · rintro ⟨x,rfl⟩
      rw [← w]
      exact (e _).property
  equiv_iff x y := by
    rw [← Quotient.eq, ← e.injective.eq_iff, Subtype.ext_iff, w, w]

/-- If every label is allowed, a bijection with the unbundled label type suffices. -/
theorem ofLabels (e : Quotient s ≃ I) (w : ∀ x, e (Quotient.mk s x) = f x) :
    ClassifiedBy s f (fun _ => True) :=
  ofEquiv (e.trans (Equiv.subtypeUnivEquiv (p := fun _ : I => True) (fun _ => trivial)).symm) w

variable {Y J : Type*}

/-- Adding auxiliary data leaves the classification unchanged if every
object acquires the extra data and equivalence forgets it. -/
theorem comap (h : ClassifiedBy s f P) (g : Y → X) (hg : Function.Surjective g) :
    ClassifiedBy (Setoid.comap g s) (f ∘ g) P where
  exists_iff i := (h.exists_iff i).trans hg.exists
  equiv_iff x y := h.equiv_iff (g x) (g y)

/-- Classify a new relation by applying a function to a complete invariant.
This is useful for forgetting structure, for instance the orientation of
a braiding. The image describes precisely the realizable new labels. -/
theorem image (h : ClassifiedBy s f P) {t : Setoid X} (g : I → J)
    (identify : ∀ x y, t.r x y ↔ g (f x) = g (f y)) :
    ClassifiedBy t (g ∘ f) (fun j => ∃ i, P i ∧ g i = j) where
  exists_iff j := by
    constructor
    · rintro ⟨i,p,rfl⟩
      obtain ⟨x,rfl⟩ := (h.exists_iff i).mp p
      exact ⟨x,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨f x,h.allowed x,rfl⟩
  equiv_iff := identify

/-- Forget extra data when its choices leave the invariant and equivalence
relation unchanged. Surjectivity verifies that nothing is lost. -/
theorem descend {t : Setoid Y} {f' : Y → I} (h : ClassifiedBy s f P)
    (g : X → Y) (hg : Function.Surjective g) (label : ∀ x, f' (g x) = f x)
    (relation : ∀ x y, t.r (g x) (g y) ↔ s.r x y) :
    ClassifiedBy t f' P where
  exists_iff i := by
    rw [h.exists_iff,hg.exists]
    simp only [label]
  equiv_iff y z := by
    obtain ⟨a,rfl⟩ := hg y
    obtain ⟨b,rfl⟩ := hg z
    rw [relation,h.equiv_iff,label,label]

end CatLib.ClassifiedBy

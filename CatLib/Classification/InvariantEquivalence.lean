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

end CatLib.ClassifiedBy

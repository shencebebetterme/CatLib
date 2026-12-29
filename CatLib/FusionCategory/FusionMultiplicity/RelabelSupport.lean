/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:08:29 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Relabel

/-! # Checking recoupling relabelings only on admissible fusion paths -/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules.Relabel
universe u
variable {I J : Type u} {M : Type} {k : Type u} [DecidableEq I] [DecidableEq J]
    [DecidableEq M] [Field k] {N : Rules I M} {P : Rules J M} (e : N.Relabel P)

variable [Fintype I] [Fintype J] [Fintype M]

theorem preserves_of_valid {A : N.Recoupling k} {B : P.Recoupling k}
    (h : ∀ a b c d p q, N.leftValid a b c d p → N.rightValid a b c d q →
      B.F (e.equiv a) (e.equiv b) (e.equiv c) (e.equiv d) (e.leftPath a b c d p)
        (e.rightPath a b c d q) =
      A.F a b c d p q) :
    e.Preserves A B := by
  intro a b c d p q
  by_cases valid : N.leftValid a b c d p ∧ N.rightValid a b c d q
  · exact h _ _ _ _ _ _ valid.1 valid.2
  have zero : A.F a b c d p q = 0 := by
    by_contra ne
    exact valid (A.supportF _ _ _ _ _ _ ne)
  rw [zero]
  by_contra ne
  have m := B.supportF _ _ _ _ _ _ ne
  rw [e.leftPath_valid,e.rightPath_valid] at m
  exact valid m

end CatLib.FusionMultiplicity.Rules.Relabel

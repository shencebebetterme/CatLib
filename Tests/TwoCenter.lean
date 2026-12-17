/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:59:34 +08:00
-/
import CatLib.TwoCategory.Center.Action
import CatLib.TwoCategory.Center.Tensor

open CategoryTheory Bicategory CatLib.TwoCategory.HigherCenter

variable {G H K : Type*} [Group G] [Group H] [AddCommGroup K] (r : H →* G)

example (D : BimoduleEnd r K) :
    Bicategory.Equivalence D ((toEnd r).obj ((relativeComparison r K).functor.obj D)) :=
  endRoundTrip r D

example (D : BimoduleEnd r K) (a b : H) :
    ((relativeComparison r K).functor.obj D).cell () () () a b =
    (unpack r D).compositor 1 (r a, a) (r b, b) := by
  rw [← arrow_unit r a, ← arrow_unit r b]
  simp only [unpack, act_arrow]
  rfl

#print axioms prism
#print axioms extendMap
#print axioms modificationEquiv
#print axioms evaluate_isBiequivalence
#print axioms relativeComparison
#print axioms centerComparison
#print axioms endRoundTrip
#print axioms centerRoundTrip
#print axioms moduleCoordinates
#print axioms mapCoordinates
#print axioms modification_iff
#print axioms restrict
#print axioms gray
#print axioms gauge_eq

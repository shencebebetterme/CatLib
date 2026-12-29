/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:39:13 +08:00
-/
import CatLib.TensorCategory.Extension.Cohomology
import CatLib.GroupTheory.FourCocyclePullback

/-! # Gauges in third and fourth group cohomology -/

noncomputable section
open CatLib
universe u
variable {G A : Type u} [Group G] [CommGroup A]

example (ρ : G →* MulAut A) (ω : G → G → G → A) (h : IsTwistedThreeCocycle ρ ω) :
    h.cohomologyClass = 0 ↔ ∃ j : G → G → A, ∀ a b c,
      ω a b c * j (a*b) c * j a b = ρ a (j b c) * j a (b*c) :=
  h.cohomologyClass_eq_zero_iff

example (ω : G → G → G → G → A) (h : IsFourCocycle ω) :
    h.cohomologyClass = 0 ↔ ∃ j : G → G → G → A, ∀ a b c d,
      ω a b c d = (j b c d * j a (b*c) d * j a b c) / (j (a*b) c d * j a b (c*d)) :=
  h.cohomologyClass_eq_zero_iff

example {H : Type u} [Group H] {ω : G → G → G → G → A} (h : IsFourCocycle ω) (f : H →* G) :
    scalarPullback A f 4 h.cohomologyClass = (h.comap f).cohomologyClass :=
  h.pullback_class f

#print axioms IsFourCocycle.pullback_class
#print axioms IsTwistedThreeCocycle.cohomologyClass_eq_zero_iff
#print axioms exists_twistedThreeCocycle_of_class
#print axioms IsFourCocycle.cohomologyClass_eq_zero_iff
#print axioms exists_fourCocycle_of_class

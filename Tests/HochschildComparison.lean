/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:32:15 +08:00
-/
import papers.P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology.Main

/-! # Degree two of the absolute comparison for a nonprojective algebra -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open scoped TensorProduct

universe u
example (k A : Type u) [CommRing k] [Ring A] [Algebra k A] (M : ModuleCat (A ⊗[k] Aᵐᵒᵖ)) :
    Function.Bijective (Enveloping.comparison k A M 1) ∧
      Function.Injective (Enveloping.comparison k A M 2) :=
  ⟨(Enveloping.oneEquiv k A M).bijective, Enveloping.two_injective k A M⟩

open Enveloping.SquareZero

example : witness ∉ Set.range (Enveloping.comparison ℤ A integers 2) := by
  rintro ⟨c, e⟩
  let := hochschild_vanishing 1
  rw [Subsingleton.elim c 0, map_zero] at e
  exact witness_ne_zero e.symm

#print axioms InternalHochschild.barResolves
#print axioms InternalHochschild.comonadEquiv
#print axioms ScalarExtension.adjunction
#print axioms ScalarExtension.projective_iff
#print axioms ScalarExtension.relative_iff
#print axioms ScalarExtension.all_projectives_iff
#print axioms ScalarExtension.IntegerEnvelope.counterexample
#print axioms Enveloping.equivalence
#print axioms Enveloping.iterated
#print axioms Enveloping.relativeEquiv
#print axioms Enveloping.ordinaryEquiv
#print axioms Enveloping.comparison
#print axioms Enveloping.ordinaryEquiv_apply
#print axioms Enveloping.zeroEquiv
#print axioms Enveloping.oneEquiv
#print axioms Enveloping.two_injective
#print axioms Enveloping.two_mem_iff
#print axioms CatLib.Bar.torsion_ext_two
#print axioms Enveloping.SquareZero.witness_ne_zero
#print axioms Enveloping.SquareZero.hochschild_vanishing
#print axioms Enveloping.SquareZero.counterexample

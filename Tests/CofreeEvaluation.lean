/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:30:03 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The adjoint cogenerator convention over the integers -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open CommaExact Endomorphisms Endomorphisms.IntegerArrow

example : Abelian Arrows := inferInstance
example : forget.LeftLinear Base := inferInstance
example : right.LeftLinear Base := inferInstance
example : left.LeftLinear Base := inferInstance

example : (∀ X, Mono (adj.unit.app X)) ∧ ¬ IsCoseparator E :=
  ⟨counterexample.1, not_coseparator⟩

example : Function.Injective (evaluation ℤ left E) ∧
    ¬ Function.Surjective (evaluation ℤ left E) :=
  ⟨injective, counterexample.2⟩

#print axioms CommaExact.abelian
#print axioms Endomorphisms.Gluing.adjunction
#print axioms Endomorphisms.Gluing.cofree_preserves_all
#print axioms Endomorphisms.Gluing.projection_commutes
#print axioms Endomorphisms.Gluing.projection_no_extension
#print axioms Endomorphisms.IntegerArrow.no_functionals
#print axioms Endomorphisms.IntegerArrow.hypotheses
#print axioms Endomorphisms.IntegerArrow.counterexample
#print axioms Endomorphisms.IntegerArrow.injective
#print axioms Endomorphisms.IntegerArrow.forgetLinear
#print axioms Endomorphisms.IntegerArrow.rightLinear
#print axioms Endomorphisms.IntegerArrow.leftLinear
#print axioms Endomorphisms.IntegerArrow.module_counterexample
#print axioms Endomorphisms.IntegerArrow.not_coseparator
#print axioms TensorDeformation.classEquiv
#print axioms AssociatorDeformation.classEquiv

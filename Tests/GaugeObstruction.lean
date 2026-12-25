/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:42:06 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The boundary of the printed preservation assertion -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Cosimplicial

example : Related Obstruction.A 1 Obstruction.moved ∧
    ¬Gauge Obstruction.A 1 Obstruction.moved := by
  refine ⟨Obstruction.related, fun g => Obstruction.not_cycle ?_⟩
  exact gauge_two Obstruction.counterexample.2.1 (cycle_one _ _) g

example (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) : Preserves k n n ↔ 3 ≤ n := by
  rw [preserves_iff k le_rfl, lt_self_iff_false, false_or]

example : ¬Preserves ℤ 2 2 := by
  rw [preserves_iff ℤ le_rfl]
  decide

#print axioms Cosimplicial.Words.one_commutative
#print axioms Cosimplicial.Obstruction.square_zero
#print axioms Cosimplicial.Obstruction.related
#print axioms Cosimplicial.Obstruction.project_moved
#print axioms Cosimplicial.Obstruction.defect
#print axioms Cosimplicial.Obstruction.counterexample
#print axioms Cosimplicial.map_cycle_iff
#print axioms Cosimplicial.map_related
#print axioms Cosimplicial.linearize
#print axioms Cosimplicial.basisUnits_injective
#print axioms Cosimplicial.Marked.commutative
#print axioms Cosimplicial.Marked.zero
#print axioms Cosimplicial.Marked.one
#print axioms Cosimplicial.Marked.two
#print axioms Cosimplicial.Marked.fail_zero
#print axioms Cosimplicial.Marked.fail_one
#print axioms Cosimplicial.Marked.fail_two
#print axioms Cosimplicial.Marked.obstruction
#print axioms Cosimplicial.preserves_iff

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:42:06 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Quotients of all cocycles through the top degree -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Cosimplicial Simplicial
variable {A : CosimplicialObject GrpCat} {m n : ℕ} (h : GroupCommutativeTo n A)

example (d : m ≤ n) (x : Cocycles A (m+1)) (c : A.obj ⦋m⦌) :
    classOf h d x = classOf h d ((cycleAction h d).smul c x) :=
  (classOf_eq_iff_orbit h d _ _).mpr ⟨c,rfl⟩

example (d : m+1 ≤ n) : Group (CohomologyGroup h d) := inferInstance

example (d : m+1 ≤ n) (x y : cycles h d) :
    (x : CohomologyGroup h d) = y ↔ Related A x.val y.val := quotient_eq h d x y

include h in
example (d : m ≤ n) (e : 3 ≤ n) {a b : A.obj ⦋m+1⦌}
    (z : Cycle A a) (g : Related A a b) : Cycle A b :=
  related_cycle h d (by unfold cutoff; split <;> omega) z g

#print axioms Cosimplicial.Linked
#print axioms Cosimplicial.linked_one_iff
#print axioms Cosimplicial.CommutativeTo
#print axioms Cosimplicial.GroupCommutativeTo
#print axioms Cosimplicial.CommutativeTo.units
#print axioms Cosimplicial.Cycle
#print axioms Cosimplicial.Related
#print axioms Cosimplicial.cycle_two_iff
#print axioms Cosimplicial.cycle_three_iff
#print axioms Cosimplicial.GroupCommutativeTo.mixed
#print axioms Cosimplicial.linked_of_length
#print axioms Cosimplicial.linked_gap
#print axioms Cosimplicial.below_commute
#print axioms Cosimplicial.linked_parity
#print axioms Cosimplicial.face_commute
#print axioms Cosimplicial.product_mul
#print axioms Cosimplicial.cycles
#print axioms Cosimplicial.mem_cycles
#print axioms Cosimplicial.related_equivalence
#print axioms Cosimplicial.Gauge
#print axioms Cosimplicial.gauge_equivalence
#print axioms Cosimplicial.gauge_one
#print axioms Cosimplicial.gauge_two
#print axioms Cosimplicial.gauge_three
#print axioms Cosimplicial.linked_of_skip
#print axioms Cosimplicial.alternating_alternating
#print axioms Cosimplicial.central_faces
#print axioms Cosimplicial.differential_val
#print axioms Cosimplicial.cycle_boundary
#print axioms Cosimplicial.gauge_cycle
#print axioms Cosimplicial.related_cycle
#print axioms Cosimplicial.cycleAction
#print axioms Cosimplicial.Cohomology
#print axioms Cosimplicial.classOf_eq
#print axioms Cosimplicial.classOf_eq_iff_orbit
#print axioms Cosimplicial.boundary_central
#print axioms Cosimplicial.CohomologyGroup
#print axioms Cosimplicial.groupEquiv
#print axioms Cosimplicial.quotient_eq
#print axioms Cosimplicial.classMap_one
#print axioms Cosimplicial.classMap_comp
#print axioms Cosimplicial.groupMap_eq

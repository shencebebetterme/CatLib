/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:13:19 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricForm
public import Mathlib.Algebra.Group.Equiv.Basic

/-! # Reindexing pre-metric groups -/

@[expose] public section
namespace CatLib.PreMetricForm

variable {G H k : Type*} [CommGroup G] [Finite G] [CommGroup H] [Finite H] [Field k]
  (Q : PreMetricForm k G) (e : H ≃* G)

/-- Pull back a pre-metric structure along an isomorphism of groups. -/
def reindex : PreMetricForm k H where
  q h := Q.q (e h)
  inv h := by rw [map_inv, Q.inv]
  polar_mul a b c := by simpa only [polarization, map_mul] using Q.polar_mul (e a) (e b) (e c)

theorem reindex_polar (a b : H) :
    polarization (Q.reindex e).q a b = polarization Q.q (e a) (e b) := by
  simp only [polarization, reindex, map_mul]

theorem reindex_pointedS (a b : H) : (Q.reindex e).pointedS a b = Q.pointedS (e a) (e b) :=
  congrArg Units.val (Q.reindex_polar e a b)

theorem isMetric_reindex_iff : (Q.reindex e).IsMetric ↔ Q.IsMetric := by
  constructor
  · intro h a ha
    obtain ⟨x,rfl⟩ := e.surjective a
    rw [h x (fun y => (Q.reindex_polar e x y).trans (ha _)),map_one]
  · intro h a ha
    apply e.injective
    rw [map_one]
    apply h
    intro b
    obtain ⟨x,rfl⟩ := e.surjective b
    rw [← Q.reindex_polar,ha]

end CatLib.PreMetricForm

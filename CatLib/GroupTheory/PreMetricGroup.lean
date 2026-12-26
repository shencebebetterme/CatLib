/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 03:47:58 +08:00
-/
module

public import CatLib.GroupTheory.AbelianThirdCohomology

/-! # Bundled pre-metric groups

The group and the coefficient field may live in different universes.
The quadratic function is the same one used by the trace of a braided cocycle.
-/

@[expose] public section
namespace CatLib
universe u v

/-- Finite abelian groups equipped with a units-valued quadratic form. -/
structure PreMetricGroup (k : Type v) [Field k] where
  G : Type u
  [group : CommGroup G]
  [finite : Finite G]
  form : PreMetricForm k G

attribute [instance] PreMetricGroup.group PreMetricGroup.finite

namespace PreMetricForm
variable {k : Type v} [Field k] {G : Type u} [CommGroup G] [Finite G]

/-- Bundle a form together with its group of degrees. -/
def asPreMetricGroup (Q : PreMetricForm k G) : PreMetricGroup.{u,v} k where
  G := G
  form := Q

/-- The same function regarded as an element of the group of quadratic functions. -/
def toQuadraticForm (Q : PreMetricForm k G) : AbelianThreeCocycle.quadraticForms G kˣ :=
  ⟨Q.q, Q.inv, Q.polar_mul⟩

end PreMetricForm
end CatLib

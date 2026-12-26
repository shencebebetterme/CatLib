/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:14:04 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.MultifusionCategorifications

/-! # Equivalence classes of multifusion categorifications (EGNO 9.1.4)

A realization remembers that the prescribed based ring occurs. The
equivalence relation is linear tensor equivalence, allowing the equivalence
to permute simple labels and the summands of the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory
universe u v
variable {I : Type*} {R : Type*} [Ring R]

/-- A multifusion category realizing a given based ring, with no choice of
marking retained. The tensor unit may be decomposable. -/
structure MultifusionRealization (B : BasedRingData I R) (k : Type*) [Field k] where
  carrier : Type u
  [category : Category.{v} carrier]
  [fusion : MultifusionCategory k carrier]
  realizes : Nonempty (Categorification B k carrier)

attribute [instance] MultifusionRealization.category MultifusionRealization.fusion

/-- Equivalence of underlying linear tensor categories. -/
def multifusionRealizationSetoid (B : BasedRingData I R) (k : Type*) [Field k] :
    Setoid (MultifusionRealization.{u,v} B k) :=
  tensorFamilySetoid k (fun P : MultifusionRealization B k => P.carrier)

/-- For any fixed finite based ring there are finitely many equivalence
classes of multifusion categorifications, including disconnected ones. -/
theorem finite_multifusion_categorifications (B : BasedRingData I R) (k : Type*)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (multifusionRealizationSetoid.{u,v} B k)) := by
  classical
  exact finite_multifusion_classes (C := fun P : MultifusionRealization.{u,v} B k => P.carrier)
    fun P => P.realizes.some

end CatLib.Categorification

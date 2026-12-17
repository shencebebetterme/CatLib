/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:59:45 +08:00
-/
import CatLib.RepresentationTheory.SpechtMultiplicity
import CatLib.RepresentationTheory.PartitionDiagram.DimensionSpecialize
import CatLib.RepresentationTheory.PartitionDiagram.CategoricalTrace

open CatLib CatLib.Specht CatLib.PartitionDiagram CategoryTheory MonoidalCategory

variable (k : Type) [Field k] [CharZero k] (n : ℕ) {r : ℕ}

example (V : DeligneRep (n:k)) :
    ((symmetricRibbon (DeligneRep (n:k))).trace (𝟙 V)).asHom =
    (Module.finrank k ((interpolate k n).obj V) : k) • 𝟙 (𝟙_ (DeligneRep (n:k))) := by
  rw [dimension_eq_trace, dimension_specialize]

example (q : Nat.Partition r) :
    ∃ p : Polynomial k,
      (∀ t : k, rowTrace (standard t r) (permMap (standard t r) (projector k q)) = p.eval t) ∧
      (∀ m : ℕ, p.eval (m:k) =
        (Module.finrank k (LinearMap.range (places k m r (projector k q))) : k)) :=
  ⟨schurPolynomial k q, fun t => rowTrace_projector t q, fun m => schurPolynomial_nat k m q⟩

#print axioms firstOccurrenceEquiv
#print axioms firstOccurrenceEquiv_places
#print axioms finrank_firstImage
#print axioms rowTrace_projector
#print axioms schurPolynomial_nat
#print axioms closurePolynomial_eval
#print axioms evaluate_constant
#print axioms close_trace
#print axioms dimension_retract
#print axioms dimension_iso
#print axioms dimension_split
#print axioms dimension_sum
#print axioms dimension_specialize
#print axioms RibbonStructure.trace_braided
#print axioms matrix_close
#print axioms row_closure
#print axioms row_trace_eq_close
#print axioms trace_on_row
#print axioms envelopeTrace_eq_trace
#print axioms dimension_eq_trace

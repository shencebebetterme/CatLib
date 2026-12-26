/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The transport of realised algebroids along weak equivalences out of complete contexts.
-/
public import CatLib.TwoCategory.Classification.Frames.Lifts
public import CatLib.TwoCategory.Classification.Frames.Path

@[expose] public section
/-!
# Transport along weak equivalences of complete contexts

A weak equivalence out of a complete context is a section of a strictly surjective one, followed by
a strictly surjective one, and algebroids lift along both.

## Main results

* `isWeakEquivalence_transport`: the transport of realised algebroids along a weak equivalence out
  of a complete context is a weak equivalence of nerves.
-/

universe u

open CategoryTheory CatLib.TwoCategory HigherCat

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k]

/-- **The transport along a weak equivalence out of a complete context** is a weak equivalence of
nerves. -/
theorem isWeakEquivalence_transport {z z' : BimoduleContext k 0} (θ : z ⟶ z')
    (hz : isComplete z) : IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport θ)) := by
  obtain ⟨P, s, p, q, hp, rfl, hps, hqs⟩ := exists_path θ hz
  have h : IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport s)) :=
    .of_comp_right (isWeakEquivalence_transport_of_surjective p hps) <| by
      change IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport (s ≫ p)))
      rw [hp]
      exact isWeakEquivalence_id _
  exact h.comp (isWeakEquivalence_transport_of_surjective q hqs)

end CatLib.HigherCategory.MultifusionClassification

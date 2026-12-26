/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The extension of a fully faithful functor to the Karoubi envelope is an equivalence when the
target is idempotent complete and every object of it is a retract of an image.
-/
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

@[expose] public section
/-! # The extension of a fully faithful functor to the Karoubi envelope -/

open CategoryTheory

namespace CategoryTheory.Idempotents

variable {C D : Type*} [Category C] [Category D] (G : C ⥤ D)

/-- The extension of a fully faithful functor to the Karoubi envelopes is full. -/
theorem functorExtension₂_obj_full [G.Full] [G.Faithful] :
    ((functorExtension₂ C D).obj G).Full where
  map_surjective {P Q} h := by
    let f : G.obj P.X ⟶ G.obj Q.X := h.f
    have hf : G.map (G.preimage f) = f := G.map_preimage f
    refine ⟨⟨G.preimage f, G.map_injective ?_⟩, ?_⟩
    · rw [G.map_comp, G.map_comp, hf]
      exact h.comm
    · ext
      exact hf

end CategoryTheory.Idempotents

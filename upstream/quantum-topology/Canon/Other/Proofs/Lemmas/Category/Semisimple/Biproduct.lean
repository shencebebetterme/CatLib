/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.Semisimple

@[expose] public section
/-!
# Semisimple objects in the presence of finite biproducts
-/

universe v u

namespace Canon

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object is semisimple exactly when it is isomorphic to a chosen finite biproduct of simple
objects. -/
theorem isSemisimpleObject_iff [HasFiniteBiproducts C] {X : C} :
    IsSemisimpleObject X ↔
      ∃ (n : ℕ) (f : Fin n → C), (∀ i, Simple (f i)) ∧ Nonempty (X ≅ ⨁ f) :=
  ⟨fun ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ => ⟨n, f, hf, ⟨e ≪≫ biproduct.uniqueUpToIso f hb⟩⟩,
    fun ⟨n, f, hf, ⟨e⟩⟩ => ⟨n, f, hf, biproduct.bicone f, ⟨biproduct.isBilimit f⟩, ⟨e⟩⟩⟩

end Canon

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.TensorCat.Unitary

@[expose] public section
/-! # Daggers and unitary fusion categories: first consequences -/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

theorem dagger_id (X : C) : dagger (𝟙 X) = 𝟙 X := by
  have h := dagger_comp (dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, dagger_dagger, Category.comp_id] at h
  exact h.symm

theorem dagger_smul (c : ℂ) {X Y : C} (f : X ⟶ Y) :
    dagger (c • f) = starRingEnd ℂ c • dagger f :=
  map_smulₛₗ dagger c f

theorem dagger_eq_zero_iff {X Y : C} (f : X ⟶ Y) : dagger f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← dagger_dagger f, h, map_zero]
  · intro h
    rw [h, map_zero]

/-- If the dagger of an isomorphism is its inverse, the dagger of the inverse is the
isomorphism. -/
theorem dagger_inv_of_dagger_hom {X Y : C} (e : X ≅ Y) (h : dagger e.hom = e.inv) :
    dagger e.inv = e.hom := by
  rw [← h, dagger_dagger]

end DaggerCategory

open DaggerCategory

end TensorCat

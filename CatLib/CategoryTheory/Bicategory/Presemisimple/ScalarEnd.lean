/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Linear.Semisimple
public import Mathlib.Algebra.Module.Torsion.Field

@[expose] public section
/-!
# Objects with scalar endomorphisms

## Main result

* `CatLib.HasSimpleBiproducts.simple_of_end_scalar`: such an object with a finite simple decomposition
  is simple if it is not zero.
-/

namespace CatLib.HasSimpleBiproducts
open CategoryTheory

open Limits

/-- In a presemisimple category a non-zero object with only scalar endomorphisms is simple. -/
theorem simple_of_end_scalar {C : Type*} [Category C] [Preadditive C]
    (k : Type*) [Field k] [Linear k C] {X : C} [HasSimpleBiproducts C] (hX : ¬IsZero X)
    (h : ∀ φ : X ⟶ X, ∃ c : k, φ = c • 𝟙 X) : Simple X := by
  have h0 : (𝟙 X : X ⟶ X) ≠ 0 := fun e => hX ((IsZero.iff_id_eq_zero X).2 e)
  obtain ⟨S, hS, ⟨ι, q, hq⟩, hι⟩ := exists_simple_retract_comp_ne_zero h0
  obtain ⟨c, hc⟩ := h (q ≫ ι)
  have hc1 : c • ι = ι := by
    have := congrArg (ι ≫ ·) hc
    simp only [reassoc_of% hq, Linear.comp_smul, Category.comp_id] at this
    exact this.symm
  have hι0 : ι ≠ 0 := by simpa using hι
  have hc' : c = 1 := smul_left_injective k hι0 (hc1.trans (one_smul k ι).symm)
  exact Simple.of_iso ⟨q, ι, by rw [hc, hc', one_smul], hq⟩

end CatLib.HasSimpleBiproducts

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Centralizer.
-/
module
public import CatLib.TensorCategory.Centralizer.Laws

@[expose] public section
/-! # Lemmas on centralizers in braided monoidal categories -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-! ### The relation `Centralize` -/

/-- Centralizing is a symmetric relation, as an equivalence. -/
theorem centralize_comm {X Y : C} : Centralize X Y ↔ Centralize Y X :=
  ⟨Centralize.symm, Centralize.symm⟩

/-- The objects centralized by `X` are closed under tensor products. -/
theorem Centralize.tensor_right {X Y₁ Y₂ : C} (h₁ : Centralize X Y₁) (h₂ : Centralize X Y₂) :
    Centralize X (Y₁ ⊗ Y₂) :=
  (h₁.symm.tensor_left h₂.symm).symm

/-! ### Centralizers of classes of objects -/

/-! ### The Müger centre -/

variable (C) in
/-- The unit object is transparent. -/
theorem mugerCenter_unit : mugerCenter C (𝟙_ C) :=
  centralizer_unit ⊤

end CatLib.TensorCategory

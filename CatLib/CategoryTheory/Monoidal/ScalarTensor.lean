/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:39:33 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Tensor product of scalar endomorphisms -/

@[expose] public section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory

variable {k : Type*} [Semiring k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tensoring scalar endomorphisms multiplies their coefficients. -/
theorem tensor_scalars (X Y : C) (a b : k) :
    (a • 𝟙 X) ⊗ₘ (b • 𝟙 Y) = (a * b) • 𝟙 (X ⊗ Y) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end CatLib.TensorIdentityAut

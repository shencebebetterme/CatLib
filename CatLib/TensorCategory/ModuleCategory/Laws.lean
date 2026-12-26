/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
First examples and consequences of the definitions of module categories: the regular
action of a linear monoidal category on itself is bilinear.
-/
public import CatLib.TensorCategory.ModuleCategory

@[expose] public section
/-! # Lemmas on module categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

section

variable (k : Type w) [Semiring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- A bilinear action sends a zero morphism of the acted category to zero. -/
theorem ActionLinear.actionHomRight_zero (c : C) (m m' : M) : c ⊴ₗ (0 : m ⟶ m') = 0 := by
  have h := ActionLinear.actionHomRight_add (k := k) c (0 : m ⟶ m') 0
  rw [add_zero] at h
  exact left_eq_add.mp h

include k in
/-- A bilinear action sends a zero morphism of the acting category to zero. -/
theorem ActionLinear.zero_actionHomLeft (c c' : C) (m : M) : (0 : c ⟶ c') ⊵ₗ m = 0 := by
  have h := ActionLinear.add_actionHomLeft (k := k) (0 : c ⟶ c') 0 m
  rw [add_zero] at h
  exact left_eq_add.mp h

end

end CatLib.TensorCategory

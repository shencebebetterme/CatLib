/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Simple

@[expose] public section
/-! # Families of simple objects indexed by a group -/

universe w v u x x'

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

section Family

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [MonoidalCategory C]
  {G : Type x} [Group G] {G' : Type x'} [Group G']

end Family

section Scalars

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If the self-braiding of an object is a scalar, the self-braiding of an isomorphic object
is the same scalar. -/
theorem braiding_self_eq_smul_of_iso [MonoidalCategory C] [BraidedCategory C] {A B : C}
    (e : A ≅ B) {a : k} (h : (β_ A A).hom = a • 𝟙 (A ⊗ A)) :
    (β_ B B).hom = a • 𝟙 (B ⊗ B) := by
  have nat := BraidedCategory.braiding_naturality e.hom e.hom
  have h1 : (e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom) = 𝟙 (B ⊗ B) := by
    rw [tensorHom_comp_tensorHom, e.inv_hom_id, tensorHom_id, id_whiskerRight]
  calc (β_ B B).hom = ((e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom)) ≫ (β_ B B).hom := by
        rw [h1, Category.id_comp]
    _ = (e.inv ⊗ₘ e.inv) ≫ (β_ A A).hom ≫ (e.hom ⊗ₘ e.hom) := by
        rw [Category.assoc, nat]
    _ = a • 𝟙 (B ⊗ B) := by
        rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, h1]

end Scalars

end CatLib.TensorCategory

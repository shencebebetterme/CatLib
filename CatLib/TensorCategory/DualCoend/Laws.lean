/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.DualCoend

@[expose] public section
/-! # General properties of the coend of `X ⊗ X∨` -/

universe v₁ v₂ u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D}

section Universal

variable {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- A dinatural family followed by a morphism is dinatural. -/
theorem IsDinaturalDual.comp (hi : IsDinaturalDual ι i) {Z : D} (a : F ⟶ Z) :
    IsDinaturalDual ι fun L => i L ≫ a := fun A B f => by
  rw [← Category.assoc, hi f, Category.assoc]

/-- The morphisms `i_L` of a coend are jointly epimorphic. -/
theorem IsDualCoend.hom_ext (h : IsDualCoend ι F i) {Z : D} {a b : F ⟶ Z}
    (hab : ∀ L : C, i L ≫ a = i L ≫ b) : a = b := by
  exact (h.2 _ (h.1.comp a)).unique (fun _ => rfl) fun L => (hab L).symm

end Universal

end CatLib.TensorCategory

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
/-! # Functors of two variables and the direct product braiding: the tensor product functor -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal BraidedCategory

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- The first projection of a product of monoidal categories is a monoidal functor, with
identities as structure morphisms. -/
@[instance_reducible]
def prodFstMonoidal : (CategoryTheory.Prod.fst C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

/-- The second projection of a product of monoidal categories is a monoidal functor, with
identities as structure morphisms. -/
@[instance_reducible]
def prodSndMonoidal : (CategoryTheory.Prod.snd C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

attribute [local instance] prodFstMonoidal prodSndMonoidal

section Braided

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- The tensor strength `tensorμ` is an isomorphism, with inverse `tensorδ`. -/
theorem isIso_tensorμ (X Y X' Y' : C) : IsIso (tensorμ X Y X' Y') :=
  ⟨tensorδ X Y X' Y', tensorμ_tensorδ X Y X' Y', tensorδ_tensorμ X Y X' Y'⟩

/-- The braiding of `X ⊗ Y` with `X' ⊗ Y'`, followed by the tensor strength, is the tensor
strength followed by the tensor product of the braidings of `X` with `X'` and of `Y` with
`Y'`, and then by the double braiding of `X` and `Y'` whiskered by `X'` and `Y`. -/
theorem braiding_tensor_comp_tensorμ (X Y X' Y' : C) :
    (β_ (X ⊗ Y) (X' ⊗ Y')).hom ≫ tensorμ X' Y' X Y =
      tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) ≫
        (𝟙 _ ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _) := by
  simp only [tensorμ, braiding_tensor_left_hom, braiding_tensor_right_hom, tensorHom_def]
  monoidal

/-- The tensor strength intertwines the tensor product of the braidings of `X` with `X'` and
of `Y` with `Y'` with the braiding of `X ⊗ Y` with `X' ⊗ Y'` exactly when the double braiding
of `X` and `Y'`, whiskered by `X'` and `Y`, is an identity. -/
theorem tensorμ_comp_braiding_iff (X Y X' Y' : C) :
    tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) =
        (β_ (X ⊗ Y) (X' ⊗ Y')).hom ≫ tensorμ X' Y' X Y ↔
      X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y = 𝟙 _ := by
  rw [braiding_tensor_comp_tensorμ]
  constructor
  · intro h
    have := isIso_tensorμ X Y X' Y'
    have h1 : (𝟙 _ ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _ :
        (X' ⊗ X) ⊗ (Y' ⊗ Y) ⟶ (X' ⊗ X) ⊗ (Y' ⊗ Y)) = 𝟙 _ := by
      have h2 := h.symm
      rw [← Category.assoc] at h2
      exact (cancel_epi (tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom))).mp
        (by rw [h2, Category.comp_id])
    have h3 : X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y =
        𝟙 _ ⊗≫ (𝟙 _ ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _ :
        (X' ⊗ X) ⊗ (Y' ⊗ Y) ⟶ (X' ⊗ X) ⊗ (Y' ⊗ Y)) ⊗≫ 𝟙 _ := by
      monoidal
    rw [h3, h1]
    monoidal
  · intro h
    rw [h]
    monoidal

variable {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E'] [BraidedCategory E']

variable {C' : Type u₄} [Category.{v₄} C'] [MonoidalCategory C'] [BraidedCategory C']
  {D' : Type u₅} [Category.{v₅} D'] [MonoidalCategory D'] [BraidedCategory D']

end Braided

end CatLib.TensorCategory

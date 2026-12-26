/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Completeness
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
/-! # Natural transformations between biadditive functors on decomposed objects -/

namespace CategoryTheory.Semisimple

open Limits CategoryTheory.Prod

universe v₁ v₂ v₃ u₁ u₂ u₃ w₁ w₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- A functor of two variables is biadditive when it is additive on morphisms in each variable
separately. -/
structure IsBiadditive (P : C₁ × C₂ ⥤ E) : Prop where
  /-- Additivity in the first variable. -/
  map_add_left {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} (f f' : Z₁ ⟶ Z₁') (g : Z₂ ⟶ Z₂') :
    P.map ((f + f') ×ₘ g) = P.map (f ×ₘ g) + P.map (f' ×ₘ g)
  /-- Additivity in the second variable. -/
  map_add_right {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} (f : Z₁ ⟶ Z₁') (g g' : Z₂ ⟶ Z₂') :
    P.map (f ×ₘ (g + g')) = P.map (f ×ₘ g) + P.map (f ×ₘ g')

namespace IsBiadditive

variable {P : C₁ × C₂ ⥤ E}

/-- A biadditive functor sends sums in the two variables to the double sum. -/
theorem map_sum_sum (hP : IsBiadditive P) {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} {α β : Type*}
    (s : Finset α) (s' : Finset β) (f : α → (Z₁ ⟶ Z₁')) (g : β → (Z₂ ⟶ Z₂')) :
    P.map ((∑ a ∈ s, f a) ×ₘ (∑ b ∈ s', g b)) = ∑ a ∈ s, ∑ b ∈ s', P.map (f a ×ₘ g b) := by
  have h1 : ∀ g' : Z₂ ⟶ Z₂', P.map ((∑ a ∈ s, f a) ×ₘ g') = ∑ a ∈ s, P.map (f a ×ₘ g') :=
    fun g' => map_sum (AddMonoidHom.mk' (fun f' : Z₁ ⟶ Z₁' => P.map (f' ×ₘ g'))
      fun f' f'' => hP.map_add_left f' f'' g') f s
  have h2 : ∀ f' : Z₁ ⟶ Z₁', P.map (f' ×ₘ (∑ b ∈ s', g b)) = ∑ b ∈ s', P.map (f' ×ₘ g b) :=
    fun f' => map_sum (AddMonoidHom.mk' (fun g' : Z₂ ⟶ Z₂' => P.map (f' ×ₘ g'))
      fun g' g'' => hP.map_add_right f' g' g'') g s'
  rw [h1]
  exact Finset.sum_congr rfl fun a _ => h2 (f a)

variable {I₁ : Type w₁} {I₂ : Type w₂} {X₁ : I₁ → C₁} {X₂ : I₂ → C₂}

/-- The identity of the value of a biadditive functor at a pair of decomposed objects is the
sum of the images of the projections to the summands followed by the images of the
inclusions. -/
theorem sum_map_π_comp_map_ι (hP : IsBiadditive P) {Z₁ : C₁} {Z₂ : C₂}
    (D₁ : Decomposition X₁ Z₁) (D₂ : Decomposition X₂ Z₂) :
    ∑ a, ∑ b, P.map (D₁.π a ×ₘ D₂.π b) ≫ P.map (D₁.ι a ×ₘ D₂.ι b) = 𝟙 (P.obj (Z₁, Z₂)) := by
  rw [← P.map_id, prod_id, ← D₁.total, ← D₂.total, hP.map_sum_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (P.map_comp _ _).symm

/-- A morphism out of the value of a biadditive functor at a pair of decomposed objects is
determined by its composites with the images of the inclusions of the summands. -/
theorem hom_ext_of_decomposition (hP : IsBiadditive P) {Z₁ : C₁} {Z₂ : C₂}
    (D₁ : Decomposition X₁ Z₁) (D₂ : Decomposition X₂ Z₂) {W : E} {φ ψ : P.obj (Z₁, Z₂) ⟶ W}
    (h : ∀ a b, P.map (D₁.ι a ×ₘ D₂.ι b) ≫ φ = P.map (D₁.ι a ×ₘ D₂.ι b) ≫ ψ) : φ = ψ := by
  have key : ∀ χ : P.obj (Z₁, Z₂) ⟶ W,
      χ = ∑ a, ∑ b, P.map (D₁.π a ×ₘ D₂.π b) ≫ P.map (D₁.ι a ×ₘ D₂.ι b) ≫ χ := by
    intro χ
    conv_lhs => rw [← Category.id_comp χ, ← hP.sum_map_π_comp_map_ι D₁ D₂]
    simp only [Preadditive.sum_comp, Category.assoc]
  rw [key φ, key ψ]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h]

end IsBiadditive

variable {I₁ : Type w₁} {I₂ : Type w₂} {X₁ : I₁ → C₁} {X₂ : I₂ → C₂} {P Q : C₁ × C₂ ⥤ E}

/-- Two natural transformations between functors of two variables, the first of which is
biadditive, are equal as soon as they have the same components at the pairs of members of two
families of which every object is a finite direct sum. -/
theorem natTrans_ext_of_decomposition (h₁ : ∀ Z : C₁, Nonempty (Decomposition X₁ Z))
    (h₂ : ∀ Z : C₂, Nonempty (Decomposition X₂ Z)) (hP : IsBiadditive P) {τ τ' : P ⟶ Q}
    (h : ∀ i j, τ.app (X₁ i, X₂ j) = τ'.app (X₁ i, X₂ j)) : τ = τ' := by
  ext ⟨Z₁, Z₂⟩
  obtain ⟨D₁⟩ := h₁ Z₁
  obtain ⟨D₂⟩ := h₂ Z₂
  refine hP.hom_ext_of_decomposition D₁ D₂ fun a b => ?_
  rw [τ.naturality, τ'.naturality, h]

end CategoryTheory.Semisimple

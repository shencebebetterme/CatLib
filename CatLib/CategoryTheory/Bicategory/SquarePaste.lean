/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The calculus of squares in a bicategory: pasting side by side, pasting one above the other, and
the change of the vertical legs.
-/
public import CatLib.TwoCategory.Gray.FullyDualPair

@[expose] public section
/-! # Pasting of squares in a bicategory -/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two squares `σ : u ≫ y ≅ x ≫ u'` and `τ : v ≫ z ≅ y ≫ v'` pasted one above the other along
the common horizontal 1-cell `y`. -/
def sqVPaste {a a' b b' c c' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
    {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') :
    (u ≫ v) ≫ z ≅ x ≫ u' ≫ v' :=
  α_ u v z ≪≫ whiskerLeftIso u τ ≪≫ (α_ u y v').symm ≪≫ whiskerRightIso σ v' ≪≫ α_ x u' v'

/-- 2-cells between the vertical legs of two pairs of squares, commuting with the squares,
commute with the squares pasted side by side. -/
theorem sqPaste2_legs {a₀ a₁ a₂ b₀ b₁ b₂ : B} {u₀ u₀' : a₀ ⟶ b₀} {u₁ u₁' : a₁ ⟶ b₁}
    {u₂ u₂' : a₂ ⟶ b₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂}
    {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {σ₁' : u₀' ≫ y₁ ≅ x₁ ≫ u₁'}
    {σ₂' : u₁' ≫ y₂ ≅ x₂ ≫ u₂'} {μ₀ : u₀ ⟶ u₀'} {μ₁ : u₁ ⟶ u₁'} {μ₂ : u₂ ⟶ u₂'}
    (h₁ : μ₀ ▷ y₁ ≫ σ₁'.hom = σ₁.hom ≫ x₁ ◁ μ₁)
    (h₂ : μ₁ ▷ y₂ ≫ σ₂'.hom = σ₂.hom ≫ x₂ ◁ μ₂) :
    μ₀ ▷ (y₁ ≫ y₂) ≫ (FullyDualPair.sqPaste2 σ₁' σ₂').hom =
      (FullyDualPair.sqPaste2 σ₁ σ₂).hom ≫ (x₁ ≫ x₂) ◁ μ₂ := by
  simp only [FullyDualPair.sqPaste2, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h₂,
    whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- The interchange of the two pastings of squares: four squares pasted first one above the
other and then side by side, or first side by side and then one above the other. -/
theorem sqPaste2_sqVPaste {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁}
    {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁)
    (τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂) :
    FullyDualPair.sqPaste2 (sqVPaste σ₁ τ₁) (sqVPaste σ₂ τ₂) =
      sqVPaste (FullyDualPair.sqPaste2 σ₁ σ₂) (FullyDualPair.sqPaste2 τ₁ τ₂) := by
  ext
  simp only [FullyDualPair.sqPaste2, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ u₀ ◁ τ₁.hom ▷ z₂ ⊗≫ (σ₁.hom ▷ (v₁ ≫ z₂) ≫ (x₁ ≫ u₁) ◁ τ₂.hom) ⊗≫
          x₁ ◁ σ₂.hom ▷ v₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ u₀ ◁ τ₁.hom ▷ z₂ ⊗≫ ((u₀ ≫ y₁) ◁ τ₂.hom ≫ σ₁.hom ▷ (y₂ ≫ v₂)) ⊗≫
          x₁ ◁ σ₂.hom ▷ v₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.TensorAssociator

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

end CategoryTheory.Bicategory.TensorAssociator

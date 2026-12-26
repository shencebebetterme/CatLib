/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.TwoCategory.StateSum.StateSumIndependence
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section
/-! # Composition along the two sides of the pentagon -/

namespace DouglasReutter

open CategoryTheory Bicategory TensorActions
open scoped TensorProduct DirectSum

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

section Halves

variable (M : TensorActions B) {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The short side in the positive direction: `a₁` on `0234`, the inverse interchanger of
`[012]` and `[234]`, and `a₃` on `0124`, each whiskered with 1-morphisms. -/
def composeShortPos (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄) :
    pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ :=
  eqToHom (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄).symm ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ◁ a₁)) ≫
    eqToHom (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄).symm ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.interchange t₀₁₂ t₂₃₄).inv ▷ t₀₂₄)) ≫
    eqToHom (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄).symm ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ◁ a₃)) ≫
    eqToHom (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄).symm

/-- The short side in the negative direction: `b₃` on `0124`, the interchanger of `[012]` and
`[234]`, and `b₁` on `0234`, each whiskered with 1-morphisms. -/
def composeShortNeg (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄) :
    eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ ⟶
      pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ :=
  eqToHom (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄) ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ◁ b₃)) ≫
    eqToHom (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄) ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.interchange t₀₁₂ t₂₃₄).hom ▷ t₀₂₄)) ≫
    eqToHom (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄) ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ◁ b₁)) ≫
    eqToHom (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄)

/-- The long side in the positive direction: `a₄` on `0123`, `a₂` on `0134` and `a₀` on `1234`,
each whiskered with 1-morphisms. -/
def composeLongPos (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄) :
    pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ :=
  ((M.tensorRight O₃₄).map a₄ ▷ t₀₃₄) ≫ eqToHom (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄) ≫
    ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ a₂)) ≫
    eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄) ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map a₀ ▷ t₀₁₄))

/-- The long side in the negative direction: `b₀` on `1234`, `b₂` on `0134` and `b₄` on `0123`,
each whiskered with 1-morphisms. -/
def composeLongNeg (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) :
    eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ ⟶
      pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ :=
  (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map b₀ ▷ t₀₁₄)) ≫
    eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄).symm ≫
    ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ b₂)) ≫
    eqToHom (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄).symm ≫ ((M.tensorRight O₃₄).map b₄ ▷ t₀₃₄)

end Halves

variable [∀ a b : B, Preadditive (a ⟶ b)] {M : TensorActions B}

end DouglasReutter

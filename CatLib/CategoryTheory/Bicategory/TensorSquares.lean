/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The modification law for the constraints of a tensor product, between tensored squares.
-/
public import CatLib.CategoryTheory.Bicategory.SquareCalculus

@[expose] public section
/-! # The modification law for the constraints of a tensor product -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B}

/-- Pasting along a common leg preserves commuting 2-cells between legs. -/
theorem LegsComm.pasteNat {c c' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'}
    {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {w w₂ : c ⟶ c'} {n : u ≫ x' ≅ x ≫ v}
    {m : u₂ ≫ x' ≅ x ≫ v₂} {n' : v ≫ y' ≅ y ≫ w} {m' : v₂ ≫ y' ≅ y ≫ w₂}
    {r : u ⟶ u₂} {s : v ⟶ v₂} {t : w ⟶ w₂} (h : LegsComm n m r s) (h' : LegsComm n' m' s t) :
    LegsComm (Bicategory.pasteNat n n') (Bicategory.pasteNat m m') r t :=
  sqPaste2_legs h h'

end Plain

namespace TensorAssociator

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

section

variable {X Y Z X' Y' Z' X₁ Y₁ Z₁ X₁' Y₁' Z₁' : M} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
  {p₁ : X₁ ⟶ X₁'} {q₁ : Y₁ ⟶ Y₁'} {r₁ : Z₁ ⟶ Z₁'} {x : X ⟶ X₁} {y : Y ⟶ Y₁} {z : Z ⟶ Z₁}
  {x' : X' ⟶ X₁'} {y' : Y' ⟶ Y₁'} {z' : Z' ⟶ Z₁'}
  (σ : p ≫ x' ≅ x ≫ p₁) (τ : q ≫ y' ≅ y ≫ q₁) (υ : r ≫ z' ≅ z ≫ r₁)

end

variable {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'}
  {x x₂ : a ⟶ b} {x' x₂' : a' ⟶ b'} {y y₂ : c ⟶ d} {y' y₂' : c' ⟶ d'}

end TensorAssociator

end CategoryTheory.Bicategory

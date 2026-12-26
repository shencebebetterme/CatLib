/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The split form of the tensor modification of monoidal transformation data.
-/
public import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
public import Canon.Lemmas.Bicategory.OmegaStarNaturality

@[expose] public section
/-! # The tensor modification `Π` with the type of Fig. 2.7 -/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- The modification law in a product bicategory holds componentwise. -/
theorem SquareComm.prod {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {v : c ⟶ c'}
    {v' : d ⟶ d'} {x x₂ : a ⟶ b} {x' x₂' : a' ⟶ b'} {y y₂ : c ⟶ d} {y' y₂' : c' ⟶ d'}
    {σ : u ≫ x' ≅ x ≫ u'} {σ₂ : u ≫ x₂' ≅ x₂ ≫ u'} {τ : v ≫ y' ≅ y ≫ v'}
    {τ₂ : v ≫ y₂' ≅ y₂ ≫ v'} {p : x ⟶ x₂} {p' : x' ⟶ x₂'} {q : y ⟶ y₂} {q' : y' ⟶ y₂'}
    (hσ : SquareComm σ σ₂ p p') (hτ : SquareComm τ τ₂ q q') :
    SquareComm (u := (u ×ₘ v : (a, c) ⟶ (a', c'))) (v := (u' ×ₘ v' : (b, d) ⟶ (b', d')))
      (x := (x ×ₘ y : (a, c) ⟶ (b, d))) (y := (x₂ ×ₘ y₂ : (a, c) ⟶ (b, d)))
      (x' := (x' ×ₘ y' : (a', c') ⟶ (b', d'))) (y' := (x₂' ×ₘ y₂' : (a', c') ⟶ (b', d')))
      (Iso.prod σ τ) (Iso.prod σ₂ τ₂) (p ×ₘ q) (p' ×ₘ q') :=
  Prod.ext hσ hτ

variable (S : TensorAssociator M)

/-- The tensor of two pairs of 2-cells that satisfy the modification law satisfies it for the
tensors of the squares. -/
theorem TensorAssociator.tensorNat_squareComm {a b a' b' c d c' d' : M} {u : a ⟶ a'}
    {u' : b ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {x x₂ : a ⟶ b} {x' x₂' : a' ⟶ b'} {y y₂ : c ⟶ d}
    {y' y₂' : c' ⟶ d'} {σ : u ≫ x' ≅ x ≫ u'} {σ₂ : u ≫ x₂' ≅ x₂ ≫ u'} {τ : v ≫ y' ≅ y ≫ v'}
    {τ₂ : v ≫ y₂' ≅ y₂ ≫ v'} {p : x ⟶ x₂} {p' : x' ⟶ x₂'} {q : y ⟶ y₂} {q' : y' ⟶ y₂'}
    (hσ : SquareComm σ σ₂ p p') (hτ : SquareComm τ τ₂ q q') :
    SquareComm (S.tensorNat σ τ) (S.tensorNat σ₂ τ₂) (S.tensor.map₂ (p ×ₘ q))
      (S.tensor.map₂ (p' ×ₘ q')) :=
  SquareComm.map S.tensor (SquareComm.prod hσ hτ)

/-- The tensorators satisfy the modification law, from the pasting of two tensored squares to
the tensor of the pasted squares. -/
theorem TensorAssociator.tensorator_squareComm {a b e a' b' e' c d k c' d' k' : M} {u : a ⟶ a'}
    {u₁ : b ⟶ b'} {u₂ : e ⟶ e'} {v : c ⟶ c'} {v₁ : d ⟶ d'} {v₂ : k ⟶ k'} {x₁ : a ⟶ b}
    {x₂ : b ⟶ e} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ e'} {y₁ : c ⟶ d} {y₂ : d ⟶ k} {y₁' : c' ⟶ d'}
    {y₂' : d' ⟶ k'} (σ₁ : u ≫ x₁' ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ x₂' ≅ x₂ ≫ u₂)
    (τ₁ : v ≫ y₁' ≅ y₁ ≫ v₁) (τ₂ : v₁ ≫ y₂' ≅ y₂ ≫ v₂) :
    SquareComm (pasteNat (S.tensorNat σ₁ τ₁) (S.tensorNat σ₂ τ₂))
      (S.tensorNat (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂)) (tensorator S.tensor x₁ x₂ y₁ y₂).hom
      (tensorator S.tensor x₁' x₂' y₁' y₂').hom :=
  SquareComm.inv _ _ (SquareComm.mapComp_hom S.tensor (a := (a, c)) (b := (b, d))
    (a' := (a', c')) (b' := (b', d')) (b₁ := (e, k)) (b₁' := (e', k')) (u := u ×ₘ v)
    (v := u₁ ×ₘ v₁) (w := u₂ ×ₘ v₂) (x := x₁ ×ₘ y₁) (x' := x₁' ×ₘ y₁') (y := x₂ ×ₘ y₂)
    (y' := x₂' ×ₘ y₂') (Iso.prod σ₁ τ₁) (Iso.prod σ₂ τ₂))

variable {M' : Type u₂} [Bicategory.{w₂, v₂} M'] {S : TensorAssociator M}
  {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ : MonoidalHomomorphismData U U'}

end CategoryTheory.Bicategory

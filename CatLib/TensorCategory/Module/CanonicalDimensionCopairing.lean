/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:01:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.FrobeniusCoalgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Frobenius structures from nondegenerate bimodule coproducts

A bimodule map is determined by its value on the algebra unit. If that
value is a coevaluation, the two transposes of multiplication coincide.
This recovers the Frobenius counit and coassociativity.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [Category* E] [MonoidalCategory E] {A : E} [MonObj A]
  {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s)
  (p : ExactPairing A A) (cup : η[A] ≫ s = p.coevaluation')

include hs cup

private theorem transpose_right : s = @tensorRightHomEquiv E _ _ A A A A p μ[A] := by
  change s = (ρ_ A).inv ≫ A ◁ p.coevaluation' ≫ (α_ _ _ _).inv ≫ μ[A] ▷ A
  rw [← cup, whiskerLeft_comp, Category.assoc, ← hs.1, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

private theorem transpose_left : s = @tensorLeftHomEquiv E _ _ A A A A p μ[A] := by
  change s = (λ_ A).inv ≫ p.coevaluation' ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ μ[A]
  rw [← cup, comp_whiskerRight, Category.assoc, ← hs.2, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- When both transposes of multiplication coincide, the cap of the
pairing satisfies the associative bilinear-form identity. -/
private theorem cap_invariant :
    μ[A] ▷ A ≫ p.evaluation' = (α_ A A A).hom ≫ A ◁ μ[A] ≫ p.evaluation' := by
  let := p
  have l := (@tensorLeftHomEquiv E _ _ A A A A p).symm_apply_apply μ[A]
  have r := (@tensorRightHomEquiv E _ _ A A A A p).symm_apply_apply μ[A]
  rw [← transpose_left hs p cup] at l
  rw [← transpose_right hs p cup] at r
  change A ◁ s ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom = μ[A] at l
  change s ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A ≫ (ρ_ A).hom = μ[A] at r
  change _ ≫ ε_ A A = _ ≫ _ ≫ ε_ A A
  conv => lhs; rw [← l]
  conv => rhs; rw [← r]
  calc
    _ = 𝟙 ((A ⊗ A) ⊗ A) ⊗≫ (A ◁ s) ▷ A ⊗≫
        (ε_ A A ▷ (A ⊗ A) ≫ (𝟙_ E) ◁ ε_ A A) ⊗≫ 𝟙 _ := by
      rw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [whiskerLeft_comp]
      monoidal

/-- A bimodule coproduct whose unit value is a coevaluation is the
coproduct of a Frobenius algebra for the original multiplication. -/
theorem exists_frobenius_of_copairing :
    ∃ c : ComonObj A, @IsFrobeniusAlgebraObject E _ _ A _ c ∧ c.comul = s := by
  let := p
  let t := (ρ_ A).inv ≫ A ◁ η[A] ≫ ε_ A A
  have invariant := cap_invariant hs p cup
  have cap : ε_ A A = μ[A] ≫ t := by
    dsimp only [t]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    change _ = _ ≫ _ ≫ μ[A] ▷ A ≫ p.evaluation'
    rw [invariant, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, MonObj.mul_one]
    monoidal
  exact ⟨FrobeniusPairing.comonObj t cap, FrobeniusPairing.isFrobenius t cap,
    (transpose_right hs p cup).symm⟩

end CatLib.CanonicalAlgebra

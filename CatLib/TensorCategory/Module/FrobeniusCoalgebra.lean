/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:25:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.FrobeniusComultiplication
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The coalgebra of a perfect associative form (EGNO 7.20.1–3)

The two counit axioms are the triangle identities for the given pairing.
Coassociativity follows by inserting the cup and using right linearity
of the transpose of multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A] [ExactPairing A A]
    (t : A ⟶ 𝟙_ C) (cap : ε_ A A = μ[A] ≫ t)
include cap

/-- The first counit identity, using the cup to the right of the input. -/
theorem counit_comul : comul A ≫ t ▷ A = (λ_ A).inv := by
  dsimp [comul, tensorRightHomEquiv]
  rw [Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight, ← cap,
    ExactPairing.coevaluation_evaluation, Iso.inv_hom_id_assoc]

/-- The second counit identity, using the other transpose of multiplication. -/
theorem comul_counit : comul A ≫ A ◁ t = (ρ_ A).inv := by
  rw [comul_eq_leftTranspose t cap]
  dsimp [tensorLeftHomEquiv]
  rw [Category.assoc, Category.assoc, Category.assoc, ← whiskerLeft_comp, ← cap,
    ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc]

/-- Inserting the second cup before or after comultiplication produces
the same map, by the bimodule relation. -/
theorem comul_assoc :
    comul A ≫ A ◁ comul A = comul A ≫ comul A ▷ A ≫ (α_ A A A).hom := by
  have eq : comul A = (ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A := rfl
  calc
    _ = 𝟙 A ⊗≫ (comul A ▷ (𝟙_ C) ≫ (A ⊗ A) ◁ η_ A A) ⊗≫
        (A ◁ μ[A]) ▷ A ⊗≫ 𝟙 _ := by
      conv => lhs; rhs; rw [eq]
      monoidal
    _ = 𝟙 A ⊗≫ A ◁ η_ A A ⊗≫ (μ[A] ≫ comul A) ▷ A ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, (comul_bimodule t cap).2]
      monoidal
    _ = _ := by
      conv => rhs; lhs; rw [eq]
      monoidal

/-- A perfect associative form supplies a counital coassociative coalgebra. -/
@[instance_reducible] def comonObj (cap : ε_ A A = μ[A] ≫ t) : ComonObj A where
  counit := t
  comul := comul A
  counit_comul := counit_comul t cap
  comul_counit := comul_counit t cap
  comul_assoc := comul_assoc t cap

/-- This coalgebra and the original monoid satisfy both Frobenius equations. -/
theorem isFrobenius :
    letI := comonObj t cap
    IsFrobeniusAlgebraObject A :=
  comul_bimodule t cap

end CatLib.FrobeniusPairing

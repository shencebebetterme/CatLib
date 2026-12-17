/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:33:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraObjects
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Comultiplication from a perfect associative pairing

If `A` is its own dual with evaluation `(a,b) ↦ t(ab)`, inserting its
coevaluation on either side of multiplication defines the same `A`-bimodule
map `Δ : A → A ⊗ A`. In particular `Δ(1)` is the coevaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A] [ExactPairing A A]

/-- Transpose of multiplication under `Hom(A ⊗ A,A) ≃ Hom(A,A ⊗ A)`. -/
def comul : A ⟶ A ⊗ A := tensorRightHomEquiv A A A A μ[A]

variable {A} (t : A ⟶ 𝟙_ C) (cap : ε_ A A = μ[A] ≫ t)

include cap in
/-- Associativity of the evaluation form means `⟨ab,c⟩ = ⟨a,bc⟩`. -/
theorem invariant : μ[A] ▷ A ≫ ε_ A A = (α_ A A A).hom ≫ A ◁ μ[A] ≫ ε_ A A := by
  rw [cap, ← Category.assoc, MonObj.mul_assoc]
  simp only [Category.assoc]

include cap in
/-- The two cup insertions defining `Δ(a)` coincide. -/
theorem comul_eq_leftTranspose : comul A = tensorLeftHomEquiv A A A A μ[A] := by
  apply (tensorRightHomEquiv A A A A).symm.injective
  rw [comul, Equiv.symm_apply_apply]
  symm
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ η_ A A ▷ (A ⊗ A) ⊗≫ A ◁ (μ[A] ▷ A ≫ ε_ A A) ⊗≫ 𝟙 A := by
      dsimp [tensorRightHomEquiv, tensorLeftHomEquiv]
      monoidal
    _ = 𝟙 (A ⊗ A) ⊗≫ (η_ A A ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ μ[A]) ⊗≫ A ◁ ε_ A A ⊗≫ 𝟙 A := by
      rw [invariant t cap]
      monoidal
    _ = μ[A] ⊗≫ (η_ A A ▷ A ⊗≫ A ◁ ε_ A A) ⊗≫ 𝟙 A := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

include cap in
/-- The comultiplication obeys `Δ(ab) = a·Δ(b) = Δ(a)·b`. -/
theorem comul_bimodule : IsBimoduleComultiplication (comul A) := by
  constructor
  · dsimp [comul, tensorRightHomEquiv]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    calc
      _ = 𝟙 (A ⊗ A) ⊗≫ A ◁ (A ◁ η_ A A) ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ A := by monoidal
      _ = _ := by rw [MonObj.mul_assoc]; monoidal
  · rw [comul_eq_leftTranspose t cap]
    dsimp [tensorLeftHomEquiv]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    calc
      _ = 𝟙 (A ⊗ A) ⊗≫ η_ A A ▷ A ▷ A ⊗≫ A ◁ (A ◁ μ[A] ≫ μ[A]) := by monoidal
      _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal

/-- Inserting the algebra unit into `Δ` gives the coevaluation `𝟙 → A ⊗ A`. -/
theorem unit_comul : η[A] ≫ comul A = η_ A A := by
  dsimp [comul, tensorRightHomEquiv]
  calc
    _ = η_ A A ⊗≫ (η[A] ▷ A ≫ μ[A]) ▷ A := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
      monoidal
    _ = _ := by rw [MonObj.one_mul]; monoidal

end CatLib.FrobeniusPairing

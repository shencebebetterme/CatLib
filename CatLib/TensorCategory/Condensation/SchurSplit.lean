/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:42:07 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.QSystem

/-! # Recovering the dagger Frobenius laws from a cup

A comultiplication given by creating a cup on the right and then
multiplying the two left factors is automatically left-linear. For
the adjoint of multiplication this implies right-linearity as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

theorem left_linear_of_split {d : A ⟶ A ⊗ A} {u : 𝟙_ C ⟶ A ⊗ A}
    (e : d = (ρ_ A).inv ≫ A ◁ u ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    μ[A] ≫ d = A ◁ d ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  rw [e]
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ (μ[A] ▷ (𝟙_ C) ≫ A ◁ u) ⊗≫ μ[A] ▷ A := by monoidal
    _ = 𝟙 (A ⊗ A) ⊗≫ (A ⊗ A) ◁ u ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ A := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by rw [MonObj.mul_assoc]; monoidal

theorem frobenius_of_split [DaggerCategory C] [UnitaryMonoidalCategory C]
    {u : 𝟙_ C ⟶ A ⊗ A}
    (e : dagger μ[A] = (ρ_ A).inv ≫ A ◁ u ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    IsBimoduleComultiplication (dagger μ[A]) := by
  have h := left_linear_of_split e
  refine ⟨h,?_⟩
  simpa only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_whiskerLeft,
    dagger_whiskerRight,show dagger (α_ A A A).inv = _ from (associator_unitary _ _ _).symm,
    Iso.symm_inv,assoc] using congrArg dagger h

end CatLib.QuantumSchur

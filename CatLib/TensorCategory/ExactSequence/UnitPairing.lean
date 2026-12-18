/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:32:38 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.FiniteKernel
public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # The perfect unit pairing on trivial objects -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace IsSumOfTensorUnits

variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C] {X : C}

def scalar : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] k :=
  End.linearEquiv.symm.trans (TensorCategory.unitEndEquiv (C := C) (k := k)).symm.toLinearEquiv

def pairing (X : C) : (X ⟶ 𝟙_ C) →ₗ[k] Module.Dual k (𝟙_ C ⟶ X) where
  toFun f :=
    { toFun := fun p => scalar k (p ≫ f)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem finrank_eq (t : IsSumOfTensorUnits X) :
    Module.finrank k (X ⟶ 𝟙_ C) = Module.finrank k (𝟙_ C ⟶ X) := by
  obtain ⟨n,⟨e⟩⟩ := t
  rw [(Linear.homCongr k e (Iso.refl (𝟙_ C))).finrank_eq,
    (Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq,
    (biproductHomLinearEquiv k _ _).finrank_eq,(homBiproductLinearEquiv k _ _).finrank_eq]

/-- Composition, followed by reading the scalar on the tensor unit. -/
def dualEquiv (t : IsSumOfTensorUnits X) :
    (X ⟶ 𝟙_ C) ≃ₗ[k] Module.Dual k (𝟙_ C ⟶ X) := by
  have inj : Function.Injective (pairing k X) := fun f g e =>
    t.ext fun p => (scalar k).injective (LinearMap.congr_fun e p)
  refine LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  rw [Subspace.dual_finrank_eq,t.finrank_eq k]

end IsSumOfTensorUnits
end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:18:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.SquareZero

/-! # Testing the two cotensor maps on pure tensors -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Primitive
open CategoryTheory MonoidalCategory Category Limits BraidedCategory
open ModuleCat.MonoidalCategory LaxCentralCoalgebra
open scoped ComonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def Trivial (A : Comodule K) : Prop := ∀ m : A.A, A.a m = g ⊗ₜ[ℤ] m

theorem isTrivial (A : ModuleCat.{0} ℤ) : Trivial (trivial A) := by
  intro m
  change g ⊗ₜ[ℤ] (show A from m) + x ⊗ₜ[ℤ] (0 : A) = _
  erw [TensorProduct.tmul_zero,add_zero]

variable {A B : Comodule K}

theorem right_trivial (t : Trivial A) (m : A.A) :
    structureMap.rightCoaction A m = m ⊗ₜ[ℤ] g := by
  change (β_ K A.A).hom (A.a m) = _
  rw [t]
  rfl

theorem first_apply (A B : Comodule K) (m : A.A) (n : B.A) :
    structureMap.first A B (m ⊗ₜ[ℤ] n) =
      (α_ A.A K B.A).hom (structureMap.rightCoaction A m ⊗ₜ[ℤ] n) := rfl

theorem second_apply (A B : Comodule K) (m : A.A) (n : B.A) :
    second A B (m ⊗ₜ[ℤ] n) = m ⊗ₜ[ℤ] (B.a n) := rfl

theorem pair_trivial (t : Trivial A) (w : Trivial B) :
    structureMap.first A B = second A B := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change structureMap.first A B (m ⊗ₜ[ℤ] n) = second A B (m ⊗ₜ[ℤ] n)
  rw [first_apply,right_trivial t,second_apply,w]
  rfl

theorem right_M (m : K) :
    structureMap.rightCoaction M m = m ⊗ₜ[ℤ] g + twice m ⊗ₜ[ℤ] x := by
  change (β_ K K).hom (g ⊗ₜ[ℤ] m + x ⊗ₜ[ℤ] twice m) = _
  rw [map_add]
  rfl

theorem first_M (m : K) (n : B.A) :
    structureMap.first M B (m ⊗ₜ[ℤ] n) =
      m ⊗ₜ[ℤ] (g ⊗ₜ[ℤ] n) + twice m ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] n) := by
  change (α_ K K B.A).hom (structureMap.rightCoaction M m ⊗ₜ[ℤ] n) = _
  rw [right_M,TensorProduct.add_tmul,map_add]
  rfl

theorem test_M (w : Trivial B) (m : K) (n : B.A) :
    structureMap.first M B (m ⊗ₜ[ℤ] n) = second M B (m ⊗ₜ[ℤ] n) ↔
      twice m ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] n) = 0 := by
  erw [first_M,second_apply,w,add_eq_left]

end CatLib.Bimonad.Primitive

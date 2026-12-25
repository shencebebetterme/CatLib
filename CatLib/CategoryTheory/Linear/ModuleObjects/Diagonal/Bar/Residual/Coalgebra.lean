/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:48:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Free
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.GroupLike


/-! # A cocommutative bialgebra with a freely moving primitive
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Residual
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
open scoped TensorProduct
open Multiplicative
variable {k : Type u} [CommRing k]

variable (k)

/-- Diagonal tensor of the distinguished unit. -/
def double : (Free k ⊗[k] Free k)ˣ where
  val := (g k).val ⊗ₜ[k] (g k).val
  inv := (g k).inv ⊗ₜ[k] (g k).inv
  val_inv := by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.val_inv]; rfl
  inv_val := by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_val]; rfl

def coproduct : Free k →ₐ[k] Free k ⊗[k] Free k :=
  evaluate (double k) (1 ⊗ₜ[k] x k + x k ⊗ₜ[k] 1)

def augmentation : Free k →ₐ[k] k := evaluate 1 0

@[simp] theorem coproduct_g :
    coproduct k (g k) = (g k).val ⊗ₜ[k] (g k).val := evaluate_g _ _

@[simp] theorem coproduct_x :
    coproduct k (x k) = 1 ⊗ₜ[k] x k + x k ⊗ₜ[k] 1 := evaluate_x _ _

instance : Bialgebra k (Free k) :=
  Bialgebra.ofAlgHom (coproduct k) (augmentation k)
    (by
      apply hom_ext
      · simp
      · simp [TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc,
          Algebra.TensorProduct.one_def])
    (by apply hom_ext <;> simp [augmentation])
    (by apply hom_ext <;> simp [augmentation])

instance : Coalgebra.IsCocomm k (Free k) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm k (Free k) (Free k)).toAlgHom.comp (coproduct k) =
        coproduct k := by apply hom_ext <;> simp [add_comm]
    exact congrArg AlgHom.toLinearMap h

theorem groupLike_g : IsGroupLikeElem k (g k).val :=
  ⟨evaluate_g (k := k) (A := k) 1 0, coproduct_g k⟩

theorem primitive_x : Bialgebra.IsPrimitiveElem k (x k) :=
  ⟨evaluate_x (k := k) (A := k) 1 0, coproduct_x k⟩

end CatLib.ModuleObjects.Diagonal.Bar.Residual

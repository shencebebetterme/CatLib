/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:28:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Sweedler.Algebra
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # The four-dimensional Sweedler Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.Sweedler
open TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def linear (u v w z : V) : Sweedler k →ₗ[k] V where
  toFun := fun ⟨a,b,c,d⟩ => a • u + b • v + c • w + d • z
  map_add' r s := by
    cases r using cases; cases s using cases
    rw [add_mk]
    simp only [mk,add_smul]
    abel
  map_smul' r s := by
    cases s using cases
    rw [smul_mk]
    simp only [mk,RingHom.id_apply,smul_add,mul_smul]

variable (k)
@[simp] theorem linear_one (u v w z : V) : linear u v w z (1 : Sweedler k) = u := by
  simp [linear,one_eq,mk]
@[simp] theorem linear_g (u v w z : V) : linear u v w z (g k) = v := by simp [linear,g,mk]
@[simp] theorem linear_x (u v w z : V) : linear u v w z (x k) = w := by simp [linear,x,mk]
@[simp] theorem linear_y (u v w z : V) : linear u v w z (y k) = z := by simp [linear,y,mk]

variable {B : Type*} [Ring B] [Algebra k B]

theorem alg_ext {f j : Sweedler k →ₐ[k] B} (hg : f (g k) = j (g k))
    (hx : f (x k) = j (x k)) : f = j := by
  apply AlgHom.ext
  intro z
  cases z using cases
  rw [expansion,← xg]
  simp only [map_add,map_smul,map_mul,hg,hx,map_one]

/-- The universal property for g² = 1, x² = 0, gx = −xg. -/
def lift (G X : B) (i : G * G = 1) (nil : X * X = 0) (anti : G * X = -(X * G)) :
    Sweedler k →ₐ[k] B :=
  let f : Sweedler k →ₗ[k] B := linear 1 G X (X*G)
  AlgHom.ofLinearMap f (linear_one k _ _ _ _) (by
    have rg (a : Sweedler k) : f (a*g k) = f a * G := by
      induction a using induction k with
      | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul]
      | smul c a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,smul_mul_assoc]
      | _ => simp [f,mul_assoc,i]
    have rx (a : Sweedler k) : f (a*x k) = f a * X := by
      induction a using induction k with
      | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul]
      | smul c a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,smul_mul_assoc]
      | both => simp [f,mul_assoc,anti,← mul_assoc X X,nil]
      | _ => simp [f,anti,nil]
    intro a b
    induction b using induction k with
    | add b c hb hc => rw [mul_add,map_add,hb,hc,map_add,mul_add]
    | smul c b hb => rw [mul_smul_comm,map_smul,hb,map_smul,mul_smul_comm]
    | group => exact (rg a).trans (by simp [f])
    | skew => exact (rx a).trans (by simp [f])
    | one => simp [f]
    | both => rw [← xg,← mul_assoc,rg,rx,rg]; simp [f,mul_assoc])

theorem lift_g (G X : B) (i nil anti) : lift k G X i nil anti (g k) = G :=
  linear_g k _ _ _ _
theorem lift_x (G X : B) (i nil anti) : lift k G X i nil anti (x k) = X :=
  linear_x k _ _ _ _

local notation "H" => Sweedler k

def augmentation : H →ₐ[k] k := lift k 1 0 (by simp) (by simp) (by simp)

def comultiplication : H →ₐ[k] H ⊗[k] H :=
  lift k (g k ⊗ₜ[k] g k) (1 ⊗ₜ[k] x k + x k ⊗ₜ[k] g k)
    (by simp [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.one_def])
    (by simp [add_mul,mul_add,Algebra.TensorProduct.tmul_mul_tmul,tmul_neg])
    (by simp [add_mul,mul_add,Algebra.TensorProduct.tmul_mul_tmul,add_comm,tmul_neg,neg_tmul])

@[simp] theorem delta_g : comultiplication k (g k) = g k ⊗ₜ[k] g k := lift_g k ..
@[simp] theorem delta_x : comultiplication k (x k) = 1 ⊗ₜ[k] x k + x k ⊗ₜ[k] g k := lift_x k ..
@[simp] theorem aug_g : augmentation k (g k) = 1 := lift_g k ..
@[simp] theorem aug_x : augmentation k (x k) = 0 := lift_x k ..

instance : Bialgebra k (H) := by
  refine Bialgebra.ofAlgHom (comultiplication k) (augmentation k) ?_ ?_ ?_
  · apply alg_ext k <;>
      simp [Algebra.TensorProduct.one_def,Algebra.TensorProduct.map_tmul,tmul_add,add_tmul,add_assoc]
  · apply alg_ext k <;> simp [Algebra.TensorProduct.map_tmul]
  · apply alg_ext k <;> simp [Algebra.TensorProduct.map_tmul]

theorem delta_y : comultiplication k (y k) = g k ⊗ₜ[k] y k + y k ⊗ₜ[k] (1 : H) := by
  rw [← xg,map_mul,delta_g,delta_x,add_mul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

@[simp] theorem gy : g k * y k = -x k := by
  rw [← xg,← mul_assoc,gx,neg_mul,yg]

instance : HopfAlgebra k (H) where
  antipode := linear 1 (g k) (-y k) (x k)
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext
    intro z
    change LinearMap.mul' k (H) ((linear (k := k) 1 (g k) (-y k) (x k)).rTensor (H)
      (comultiplication k z)) = algebraMap k (H) (augmentation k z)
    induction z using induction k with
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add,map_add]
    | smul c a ha => simp only [map_smul,ha,Algebra.algebraMap_eq_smul_one,smul_eq_mul,mul_smul]
    | both => rw [delta_y]; simp [show augmentation k (y k) = 0 by rw [← xg,map_mul,aug_x,zero_mul]]
    | _ => simp [Algebra.TensorProduct.one_def]
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext
    intro z
    change LinearMap.mul' k (H) ((linear (k := k) 1 (g k) (-y k) (x k)).lTensor (H)
      (comultiplication k z)) = algebraMap k (H) (augmentation k z)
    induction z using induction k with
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add,map_add]
    | smul c a ha => simp only [map_smul,ha,Algebra.algebraMap_eq_smul_one,smul_eq_mul,mul_smul]
    | both => rw [delta_y]; simp [show augmentation k (y k) = 0 by rw [← xg,map_mul,aug_x,zero_mul]]
    | _ => simp [Algebra.TensorProduct.one_def]

end CatLib.Sweedler

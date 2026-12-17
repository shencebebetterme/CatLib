/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:59:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Basis
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Tensor maps between scalar models -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.BasisModel
open Module
open scoped TensorProduct
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {U V W U' V' : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U'] [AddCommGroup V'] [Module k U] [Module k V] [Module k W] [Module k U'] [Module k V']
    {X Y Z X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup X'] [AddCommGroup Y']
    [Module K X] [Module K Y] [Module K Z] [Module K X'] [Module K Y']
    [Module k X] [Module k Y] [Module k Z] [Module k X'] [Module k Y']
    [IsScalarTower k K X] [IsScalarTower k K Y] [IsScalarTower k K Z]
    [IsScalarTower k K X'] [IsScalarTower k K Y']
    {ι κ ν ι' κ' : Type*}

variable (a : BasisModel k K ι U X) (b : BasisModel k K κ V Y)

theorem tensor_map (a' : BasisModel k K ι' U' X') (b' : BasisModel k K κ' V' Y')
    (f : U →ₗ[k] U') (F : X →ₗ[K] X') (hF : ∀ x, a'.incl (f x) = F (a.incl x))
    (g : V →ₗ[k] V') (G : Y →ₗ[K] Y') (hG : ∀ y, b'.incl (g y) = G (b.incl y)) (t : U ⊗[k] V) :
    (a'.tensor b').incl (TensorProduct.map f g t) = TensorProduct.map F G ((a.tensor b).incl t) := by
  induction t with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp only [TensorProduct.map_tmul,tensor_incl_tmul,hF,hG]

theorem assoc (c : BasisModel k K ν W Z) (t : (U ⊗[k] V) ⊗[k] W) :
    (a.tensor (b.tensor c)).incl (TensorProduct.assoc k U V W t) =
      TensorProduct.assoc K X Y Z (((a.tensor b).tensor c).incl t) := by
  induction t with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul u w =>
    induction u with
    | add _ _ hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
    | tmul u v => simp only [TensorProduct.assoc_tmul,tensor_incl_tmul]

section Algebra
variable {A H : Type*} [Ring A] [Algebra k A] [Ring H] [Algebra K H] [Algebra k H] [IsScalarTower k K H]
    (m : BasisModel k K ι A H) (mul : ∀ x y, m.incl (x*y) = m.incl x * m.incl y)

include mul in
theorem tensor_mul (x y : A ⊗[k] A) :
    (m.tensor m).incl (x*y) = (m.tensor m).incl x * (m.tensor m).incl y := by
  induction x with
  | add _ _ hx hy => simp only [add_mul,map_add,hx,hy]
  | tmul x z =>
    induction y with
    | add _ _ hx hy => simp only [mul_add,map_add,hx,hy]
    | tmul y w => simp only [Algebra.TensorProduct.tmul_mul_tmul,tensor_incl_tmul,mul]

include mul in
theorem multiplication (t : A ⊗[k] A) :
    m.incl (LinearMap.mul' k A t) = LinearMap.mul' K H ((m.tensor m).incl t) := by
  induction t with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x y => exact mul x y
end Algebra
end CatLib.ScalarDescent.BasisModel

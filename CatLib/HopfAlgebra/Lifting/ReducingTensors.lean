/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:18:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Reduction
public import CatLib.HopfAlgebra.Lifting.DiagonalCommutator

/-! # Reducing coproduct identities on tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting.Reduction
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {R k : Type*} [CommRing R] [Field k] {π : R →+* k}
section
variable {A B C D E F : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
  {r : Reduction π A D} {s : Reduction π B E} {u : Reduction π C F}

theorem rTensor (u : Reduction π C F) {f : A →ₗ[R] B} {g : D →ₗ[k] E}
    (h : ∀ x, s.f (f x) = g (r.f x)) (z : A ⊗[R] C) :
    (s.tensor u).f (f.rTensor C z) = g.rTensor F ((r.tensor u).f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [h]

theorem lTensor (u : Reduction π C F) {f : A →ₗ[R] B} {g : D →ₗ[k] E}
    (h : ∀ x, s.f (f x) = g (r.f x)) (z : C ⊗[R] A) :
    (u.tensor s).f (f.lTensor C z) = g.lTensor F ((u.tensor r).f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [h]

theorem assoc (r : Reduction π A D) (s : Reduction π B E) (u : Reduction π C F)
    (z : A ⊗[R] (B ⊗[R] C)) :
    ((r.tensor s).tensor u).f ((TensorProduct.assoc R A B C).symm.toLinearMap z) =
      (TensorProduct.assoc k D E F).symm.toLinearMap ((r.tensor (s.tensor u)).f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul a b => simp

end

variable {A H : Type*} [Ring A] [Algebra R A] [Ring H] [Algebra k H]
  {r : Reduction π A H}
local notation "A₂" => A ⊗[R] A
local notation "H₂" => H ⊗[k] H
local notation "A₃" => (A₂) ⊗[R] A
local notation "H₃" => (H₂) ⊗[k] H

theorem split {B E : Type*} [AddCommGroup B] [Module R B] [AddCommGroup E] [Module k E]
    (s : Reduction π B E) {d : A →ₗ[R] A₂} {δ : H →ₗ[k] H₂}
    (h : ∀ x, (r.tensor r).f (d x) = δ (r.f x)) (z : B ⊗[R] A) :
    ((s.tensor r).tensor r).f (splitLast d z) = splitLast δ ((s.tensor r).f z) := by
  rw [splitLast, splitLast, LinearMap.comp_apply, LinearMap.comp_apply, assoc, lTensor s h]

theorem insert {F : A →ₗ[R] A₃} {f : H →ₗ[k] H₃}
    (h : ∀ x, ((r.tensor r).tensor r).f (F x) = f (r.f x)) (z : A₂) :
    (((r.tensor r).tensor r).tensor r).f (insertThree F z) =
      insertThree f ((r.tensor r).f z) := by
  simp only [insertThree, LinearMap.comp_apply]
  rw [rTensor r (assoc r r r), assoc, lTensor r h]

theorem reduce_variation {d v : A →ₗ[R] A₂} {δ w : H →ₗ[k] H₂}
    (h : ∀ x, (r.tensor r).f (d x) = δ (r.f x))
    (hv : ∀ x, (r.tensor r).f (v x) = w (r.f x)) (x : A) :
    ((r.tensor r).tensor r).f (variation d v x) = variation δ w (r.f x) := by
  simp only [variation, map_sub, map_add, rTensor r h, rTensor r hv, split r h,
    split r hv, h, hv]

theorem reduce_pentagon {d : A →ₗ[R] A₂} {δ : H →ₗ[k] H₂}
    {F : A →ₗ[R] A₃} {f : H →ₗ[k] H₃}
    (h : ∀ x, (r.tensor r).f (d x) = δ (r.f x))
    (hf : ∀ x, ((r.tensor r).tensor r).f (F x) = f (r.f x)) (x : A) :
    (((r.tensor r).tensor r).tensor r).f (pentagon d F x) =
      pentagon δ f (r.f x) := by
  simp only [pentagon, map_sub, map_add, rTensor r (rTensor r h), rTensor r (split r h),
    split (r.tensor r) h, insert hf, rTensor r hf, h, hf]

end CatLib.HopfLifting.Reduction

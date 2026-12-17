/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:39:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor coactions of a bialgebra (EGNO §§5.2 and 5.4)

The tensor coaction first moves the two coalgebra factors together and
then multiplies them, in their original order. Multiplicativity of the
coproduct and counit ensures that this defines a coaction.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightCoaction

open TensorProduct Coalgebra

variable {k H V W : Type*} [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Combine the coactions of two vectors by multiplying their coefficients. -/
def combine : V ⊗[k] H →ₗ[k] W ⊗[k] H →ₗ[k] (V ⊗[k] W) ⊗[k] H :=
  TensorProduct.curry ((LinearMap.mul' k H).lTensor _ ∘ₗ
    (tensorTensorTensorComm k V H W H).toLinearMap)

@[simp] theorem combine_tmul (x : V) (a : H) (y : W) (b : H) :
    combine (x ⊗ₜ[k] a) (y ⊗ₜ[k] b) = (x ⊗ₜ[k] y) ⊗ₜ[k] (a * b) := rfl

/-- Applying an algebra homomorphism to the coefficients commutes with combining. -/
theorem combine_lTensor {B : Type*} [Ring B] [Algebra k B] (f : H →ₐ[k] B)
    (z : V ⊗[k] H) (t : W ⊗[k] H) :
    f.toLinearMap.lTensor _ (combine z t) =
      combine (f.toLinearMap.lTensor V z) (f.toLinearMap.lTensor W t) := by
  induction z with
  | tmul x a => induction t <;> simp_all
  | add z w hz hw => simp [hz, hw]

theorem combine_rTensor {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (z : V ⊗[k] H) (t : W ⊗[k] H) :
    (TensorProduct.map f g).rTensor H (combine z t) =
      combine (f.rTensor H z) (g.rTensor H t) := by
  induction z with
  | tmul x a => induction t <;> simp_all
  | add z w hz hw => simp [hz, hw]

private theorem combine_assoc (z : V ⊗[k] H) (t : W ⊗[k] H) (a b : H) :
    TensorProduct.assoc k _ H H (combine z t ⊗ₜ[k] (a * b)) =
      combine (TensorProduct.assoc k V H H (z ⊗ₜ[k] a))
        (TensorProduct.assoc k W H H (t ⊗ₜ[k] b)) := by
  induction z with
  | tmul x c => induction t <;> simp_all [add_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add z w hz hw => simp [add_tmul, hz, hw]

section Bialgebra
variable {A : Type*} [Ring A] [Bialgebra k A] (ρ : RightCoaction k A V) (σ : RightCoaction k A W)

/-- The underlying linear map of the tensor coaction. -/
def tensorMap : V ⊗[k] W →ₗ[k] (V ⊗[k] W) ⊗[k] A :=
  TensorProduct.lift combine ∘ₗ TensorProduct.map ρ.coact σ.coact

@[simp] theorem tensorMap_tmul (x : V) (y : W) :
    tensorMap ρ σ (x ⊗ₜ[k] y) = combine (ρ.coact x) (σ.coact y) := rfl

private theorem iterate_tensorMap (z : V ⊗[k] A) (t : W ⊗[k] A) :
    TensorProduct.assoc k _ A A ((tensorMap ρ σ).rTensor A (combine z t)) =
      combine (TensorProduct.assoc k V A A (ρ.coact.rTensor A z))
        (TensorProduct.assoc k W A A (σ.coact.rTensor A t)) := by
  induction z with
  | tmul x a =>
    induction t with
    | tmul y b => exact combine_assoc (ρ.coact x) (σ.coact y) a b
    | add t w ht hw => simp [ht, hw]
  | add z w hz hw => simp [hz, hw]

/-- The tensor product of two right coactions. -/
def tensor : RightCoaction k A (V ⊗[k] W) where
  coact := tensorMap ρ σ
  coassoc := by
    refine TensorProduct.ext' fun x y => ?_
    change TensorProduct.assoc k _ A A ((tensorMap ρ σ).rTensor A (combine (ρ.coact x) (σ.coact y))) =
      (Bialgebra.comulAlgHom k A).toLinearMap.lTensor _ (combine (ρ.coact x) (σ.coact y))
    have hx := LinearMap.congr_fun ρ.coassoc x
    have hy := LinearMap.congr_fun σ.coassoc y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx hy
    rw [iterate_tensorMap, hx, hy, combine_lTensor]
    rfl
  counit := by
    refine TensorProduct.ext' fun x y => ?_
    change (Bialgebra.counitAlgHom k A).toLinearMap.lTensor _ (combine (ρ.coact x) (σ.coact y)) =
      (x ⊗ₜ[k] y) ⊗ₜ[k] (1 : k)
    rw [combine_lTensor]
    change combine ((Coalgebra.counit (R := k)).lTensor _ (ρ.coact x))
      ((Coalgebra.counit (R := k)).lTensor _ (σ.coact y)) = _
    have hx : (Coalgebra.counit (R := k)).lTensor V (ρ.coact x) = x ⊗ₜ[k] (1 : k) :=
      LinearMap.congr_fun ρ.counit x
    have hy : (Coalgebra.counit (R := k)).lTensor W (σ.coact y) = y ⊗ₜ[k] (1 : k) :=
      LinearMap.congr_fun σ.counit y
    rw [hx, hy, combine_tmul, one_mul]

/-- The tensor coaction formula of EGNO p. 93. -/
@[simp] theorem tensor_coact_tmul (x : V) (y : W) :
    (ρ.tensor σ).coact (x ⊗ₜ[k] y) = combine (ρ.coact x) (σ.coact y) := rfl

/-- The tensor unit is the ground field, with coefficient the unit of the bialgebra. -/
def unit (k A : Type*) [Field k] [Ring A] [Bialgebra k A] : RightCoaction k A k where
  coact := (TensorProduct.mk k k A).flip 1
  coassoc := by
    apply LinearMap.ext
    intro r
    change r ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (1 : A)) = r ⊗ₜ[k] comul (R := k) (1 : A)
    rw [Bialgebra.comul_one]
    rfl
  counit := by
    apply LinearMap.ext
    intro r
    change r ⊗ₜ[k] Coalgebra.counit (R := k) (1 : A) = r ⊗ₜ[k] (1 : k)
    rw [Bialgebra.counit_one]

@[simp] theorem unit_coact (r : k) : (unit k A).coact r = r ⊗ₜ[k] (1 : A) := rfl

end Bialgebra
end CatLib.RightCoaction

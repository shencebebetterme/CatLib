/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:21:21 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Colinear
public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-! # Exterior tensor product of coactions (EGNO 1.11.2(iii))

The exterior product retains both coalgebra factors, interchanging the
middle two places in the tensor product of coactions.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightCoaction
open TensorProduct Coalgebra

variable {k A B V W : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Interleave the two vector terms and the two coefficient terms. -/
def interleave : V ⊗[k] A →ₗ[k] W ⊗[k] B →ₗ[k] (V ⊗[k] W) ⊗[k] (A ⊗[k] B) :=
  TensorProduct.curry (tensorTensorTensorComm k V A W B).toLinearMap

@[simp] theorem interleave_tmul (x : V) (a : A) (y : W) (b : B) :
    interleave (x ⊗ₜ[k] a) (y ⊗ₜ[k] b) = (x ⊗ₜ[k] y) ⊗ₜ[k] (a ⊗ₜ[k] b) := rfl

theorem interleave_rTensor {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (z : V ⊗[k] A) (t : W ⊗[k] B) :
    (TensorProduct.map f g).rTensor (A ⊗[k] B) (interleave z t) =
      interleave (f.rTensor A z) (g.rTensor B t) := by
  induction z with
  | tmul x a => induction t <;> simp_all
  | add z w hz hw => simp [hz, hw]

local notation "χ" => (AlgebraTensorModule.tensorTensorTensorComm k k k k A A B B)

private lemma interleave_assoc (z : V ⊗[k] A) (t : W ⊗[k] B) (a : A) (b : B) :
    TensorProduct.assoc k _ _ _ (interleave z t ⊗ₜ[k] (a ⊗ₜ[k] b)) =
      (χ).toLinearMap.lTensor _ (interleave (TensorProduct.assoc k V A A (z ⊗ₜ[k] a))
        (TensorProduct.assoc k W B B (t ⊗ₜ[k] b))) := by
  induction z with
  | tmul x c => induction t <;> simp_all [add_tmul]
  | add z w hz hw => simp [add_tmul, hz, hw]

variable [Coalgebra k A] [Coalgebra k B]

private lemma interleave_comul (z : V ⊗[k] A) (t : W ⊗[k] B) :
    (comul (R := k)).lTensor _ (interleave z t) =
      (χ).toLinearMap.lTensor _ (interleave ((comul (R := k)).lTensor _ z)
        ((comul (R := k)).lTensor _ t)) := by
  induction z with
  | tmul x a => induction t <;> simp_all
  | add z w hz hw => simp [hz, hw]

private lemma interleave_counit (z : V ⊗[k] A) (t : W ⊗[k] B) :
    (Coalgebra.counit (R := k)).lTensor _ (interleave z t) =
      combine ((Coalgebra.counit (R := k)).lTensor _ z)
        ((Coalgebra.counit (R := k)).lTensor _ t) := by
  induction z with
  | tmul x a => induction t <;> simp_all [mul_comm]
  | add z w hz hw => simp [hz, hw]

variable (ρ : RightCoaction k A V) (σ : RightCoaction k B W)

/-- The tensor of the two coactions followed by the middle interchange. -/
def exteriorMap : V ⊗[k] W →ₗ[k] (V ⊗[k] W) ⊗[k] (A ⊗[k] B) :=
  TensorProduct.lift interleave ∘ₗ TensorProduct.map ρ.coact σ.coact

private lemma iterate_exteriorMap (z : V ⊗[k] A) (t : W ⊗[k] B) :
    TensorProduct.assoc k _ _ _ ((exteriorMap ρ σ).rTensor _ (interleave z t)) =
      (χ).toLinearMap.lTensor _ (interleave (TensorProduct.assoc k V A A (ρ.coact.rTensor A z))
        (TensorProduct.assoc k W B B (σ.coact.rTensor B t))) := by
  induction z with
  | tmul x a =>
    induction t with
    | tmul y b => exact interleave_assoc (ρ.coact x) (σ.coact y) a b
    | add t w ht hw => simp [ht, hw]
  | add z w hz hw => simp [hz, hw]

/-- The exterior tensor product of two coactions over possibly different coalgebras. -/
def exterior : RightCoaction k (A ⊗[k] B) (V ⊗[k] W) where
  coact := exteriorMap ρ σ
  coassoc := by
    refine TensorProduct.ext' fun x y => ?_
    change TensorProduct.assoc k _ _ _ ((exteriorMap ρ σ).rTensor _
        (interleave (ρ.coact x) (σ.coact y))) =
      (comul (R := k)).lTensor _ (interleave (ρ.coact x) (σ.coact y))
    have hx := LinearMap.congr_fun ρ.coassoc x
    have hy := LinearMap.congr_fun σ.coassoc y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx hy
    rw [iterate_exteriorMap, hx, hy, interleave_comul]
  counit := by
    refine TensorProduct.ext' fun x y => ?_
    change (Coalgebra.counit (R := k)).lTensor _ (interleave (ρ.coact x) (σ.coact y)) =
      (x ⊗ₜ[k] y) ⊗ₜ[k] (1 : k)
    have hx : (Coalgebra.counit (R := k)).lTensor V (ρ.coact x) = x ⊗ₜ[k] (1 : k) :=
      LinearMap.congr_fun ρ.counit x
    have hy : (Coalgebra.counit (R := k)).lTensor W (σ.coact y) = y ⊗ₜ[k] (1 : k) :=
      LinearMap.congr_fun σ.counit y
    rw [interleave_counit, hx, hy, combine_tmul, one_mul]

@[simp] theorem exterior_coact_tmul (x : V) (y : W) :
    (ρ.exterior σ).coact (x ⊗ₜ[k] y) = interleave (ρ.coact x) (σ.coact y) := rfl

theorem IsColinear.exterior {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] {π : RightCoaction k A V} {π' : RightCoaction k A V'}
    {τ : RightCoaction k B W} {τ' : RightCoaction k B W'}
    {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} (hf : IsColinear π π' f) (hg : IsColinear τ τ' g) :
    IsColinear (π.exterior τ) (π'.exterior τ') (TensorProduct.map f g) := by
  intro z
  induction z with
  | tmul x y => rw [exterior_coact_tmul, interleave_rTensor, hf, hg, map_tmul, exterior_coact_tmul]
  | add a b ha hb => simp [ha, hb]

end CatLib.RightCoaction

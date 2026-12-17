/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:33:30 +08:00
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Right convolution on tensor-valued maps

For a bialgebra `K`, the space `K ⊗ V` is a right `K`-module on its first
factor. Thus maps `K → K ⊗ V` carry a right action of the convolution
algebra of `K`. In a Hopf algebra, convolution by the identity map is
invertible even when the antipode is not bijective.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open Coalgebra WithConv
open scoped TensorProduct

variable (k K : Type*) [Field k] [Ring K] [Bialgebra k K]
    {V : Type*} [AddCommGroup V] [Module k V]

/-- Multiply on the right in the first tensor factor. -/
def rightMul (V : Type*) [AddCommGroup V] [Module k V] :
    K →ₗ[k] Module.End k (K ⊗[k] V) :=
  LinearMap.rTensorHom V ∘ₗ (LinearMap.mul k K).flip

theorem rightMul_apply (b : K) (w : K ⊗[k] V) :
    rightMul k K V b w = TensorProduct.map (LinearMap.mulRight k b) LinearMap.id w := rfl

theorem rightMul_rightMul (a b : K) (w : K ⊗[k] V) :
    rightMul k K V b (rightMul k K V a w) = rightMul k K V (a * b) w := by
  induction w using TensorProduct.inductionOn with
  | tmul x z => simp [rightMul_apply, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem rightMul_one (w : K ⊗[k] V) : rightMul k K V 1 w = w := by
  induction w using TensorProduct.inductionOn with
  | tmul x z => simp [rightMul_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Right convolution, multiplying the `K`-component of `F` by the value of `p`. -/
def rightConv (F : K →ₗ[k] K ⊗[k] V) (p : WithConv (K →ₗ[k] K)) :
    K →ₗ[k] K ⊗[k] V :=
  TensorProduct.lift (rightMul k K V).flip ∘ₗ TensorProduct.map F p.ofConv ∘ₗ comul

theorem rightConv_apply (F : K →ₗ[k] K ⊗[k] V) (p : WithConv (K →ₗ[k] K))
    (a : K) {ι : Type*} (r : Coalgebra.Repr k a ι) :
    rightConv k K F p a =
      ∑ i ∈ r.index, rightMul k K V (p.ofConv (r.right i)) (F (r.left i)) := by
  rw [rightConv, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem rightConv_mul (F : K →ₗ[k] K ⊗[k] V) (p q : WithConv (K →ₗ[k] K)) :
    rightConv k K (rightConv k K F p) q = rightConv k K F (p * q) := by
  apply LinearMap.ext
  intro a
  let r := ℛ k a
  let s := fun i => ℛ k (r.left i)
  let t := fun i => ℛ k (r.right i)
  let m := LinearMap.mul' k K ∘ₗ TensorProduct.map p.ofConv q.ofConv
  have e := congrArg (TensorProduct.lift (rightMul k K V).flip ∘ₗ TensorProduct.map F m)
    (sum_tmul_tmul_eq r s t)
  simp only [m, LinearMap.comp_apply, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
    TensorProduct.lift.tmul, LinearMap.flip_apply] at e
  rw [rightConv_apply k K _ q a r, rightConv_apply k K _ (p * q) a r]
  refine Eq.trans ?_ (e.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [rightConv_apply k K F p _ (s i), map_sum]
    exact Finset.sum_congr rfl fun j _ => rightMul_rightMul k K _ _ _
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(t i).convMul_apply, map_sum, LinearMap.sum_apply]

@[simp] theorem rightConv_one (F : K →ₗ[k] K ⊗[k] V) : rightConv k K F 1 = F := by
  apply LinearMap.ext
  intro a
  let r := ℛ k a
  have e := congrArg (TensorProduct.rid k (K ⊗[k] V)) (sum_map_tmul_counit_eq F a (repr := r))
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at e
  rw [rightConv_apply k K F 1 a r]
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
    rightMul_one]

end CatLib.YetterDrinfeld

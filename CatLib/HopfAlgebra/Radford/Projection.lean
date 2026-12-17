/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:08:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Transport
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # The Radford projection and the normal form map (EGNO 8.25.3)

For a bialgebra map π : A → K into a Hopf algebra and an algebra map
i : K → A the convolution p = id ⋆ (i S π) satisfies p ⋆ (i π) = id.
When i is a bialgebra section the projection is right K-invariant.
No finite-dimensionality or inverse antipode is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring K] [HopfAlgebra k K]
    (i : K →ₐc[k] A) (π : A →ₐc[k] K)

/-- Radford's projection p(a) = ∑ a₁ i(S(π(a₂))). -/
def projection : A →ₗ[k] A :=
  (toConv LinearMap.id * toConv (i.toLinearMap ∘ₗ antipode k ∘ₗ π.toLinearMap)).ofConv

theorem projection_apply {a : A} {ι : Type*} (r : Repr k a ι) :
    projection i π a = ∑ j ∈ r.index, r.left j * i (antipode k (π (r.right j))) :=
  r.convMul_apply _ _

/-- The antipode factor cancels under convolution, giving the normal
form reconstruction of every a ∈ A. -/
theorem projection_convolution :
    toConv (projection i π) * toConv (i.toLinearMap.comp π.toLinearMap) = toConv LinearMap.id := by
  let T := (i.toAlgHom.convPostcomp (C := A)).comp (π.toCoalgHom.convPrecomp (A := K))
  have eq : T (toConv (antipode k)) * T (toConv LinearMap.id) = 1 := by
    rw [← map_mul, LinearMap.antipode_mul_id, map_one]
  change (toConv LinearMap.id * T (toConv (antipode k))) * T (toConv LinearMap.id) = _
  rw [mul_assoc, eq, mul_one]

/-- Multiply a vector of p(A) by the image of an element of K. -/
def multiply : (projection i π).range ⊗[k] K →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map (projection i π).range.subtype i.toLinearMap

@[simp] theorem multiply_tmul (b : (projection i π).range) (h : K) :
    multiply i π (b ⊗ₜ[k] h) = b.val * i h := rfl

/-- The Sweedler expansion a ↦ ∑ p(a₁) ⊗ π(a₂) valued in the actual range. -/
def decompose : A →ₗ[k] (projection i π).range ⊗[k] K :=
  TensorProduct.map (projection i π).rangeRestrict π.toLinearMap ∘ₗ comul

theorem multiply_decompose (a : A) : multiply i π (decompose i π a) = a := by
  have eq := congrArg (fun f => f.ofConv a) (projection_convolution i π)
  let r := ℛ k a
  change (LinearMap.mul' k A) (TensorProduct.map _ _ (TensorProduct.map _ _ (comul a))) = _
  rw [← r.eq, map_sum, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
  change (∑ j ∈ r.index, projection i π (r.left j) * i (π (r.right j))) = a
  rw [r.convMul_apply] at eq
  exact eq

theorem multiply_surjective : Function.Surjective (multiply i π) :=
  fun a => ⟨decompose i π a, multiply_decompose i π a⟩

/-- Right translation by the section acts on p through the counit. -/
theorem projection_mul_inclusion (split : ∀ h : K, π (i h) = h) (a : A) (h : K) :
    projection i π (a * i h) = (counit (R := k) h) • projection i π a := by
  let r := ℛ k a
  let s := ℛ k h
  rw [projection_apply i π (r.mul (s.induced i)), projection_apply i π r]
  simp only [Repr.mul_index, Repr.induced_index, Repr.mul_left, Repr.induced_left, Function.comp_apply,
    Repr.mul_right, Repr.induced_right, map_mul, split, antipode_mul_antidistrib,
    Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ t ∈ s.index, r.left j * i (s.left t * antipode k (s.right t)) * i (antipode k (π (r.right j))) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [map_mul]
      simp only [mul_assoc]
    _ = r.left j * i (algebraMap k K (counit h)) * i (antipode k (π (r.right j))) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_mul_antipode_eq_algebraMap_counit s]
    _ = _ := by rw [AlgHomClass.commutes, Algebra.smul_def, ← Algebra.commutes (counit (R := k) h) (r.left j), mul_assoc]

end CatLib.RadfordBiproduct


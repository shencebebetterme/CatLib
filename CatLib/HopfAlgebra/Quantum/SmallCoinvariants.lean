/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The convolution argument is adapted from quantum-topology cc485809,
Lemmas/Hopf/NormalCoinvariants, with the triangular splitting in place
of a finite-dimensional integral.
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallRetraction
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.Projective

/-! # Right coinvariants in a triangular Hopf extension -/

@[expose] public section
noncomputable section
namespace CatLib.HopfTriangular
open Coalgebra HopfAlgebra TensorProduct WithConv
open scoped TensorProduct Pointwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
variable {K : Subalgebra k H} (hK : IsHopfSubalgebra K)
include hK

private theorem antipode_retraction (p : H →ₗ[k] H)
    (hpK : ∀ y ∈ K, ∀ a, p (y*a) = y*p a) (y : H) (hy : y ∈ K) (a : H) :
    (toConv (antipode k (A := H)) * toConv p) (y*a) =
      counit (R := k) y • (toConv (antipode k (A := H)) * toConv p) a := by
  obtain ⟨u,hu⟩ := hK.comul_mem _ hy
  change Algebra.TensorProduct.map K.val K.val u = comul y at hu
  have h1 (c d : H) : LinearMap.mul' k H (TensorProduct.map (antipode k) p
      (comul y * (c ⊗ₜ[k] d))) =
        antipode k c * LinearMap.mul' k H ((antipode k).rTensor H (comul y)) * p d := by
    rw [← hu]
    clear hu
    induction u with
    | add _ _ hu hv => simp only [map_add, add_mul, mul_add, hu, hv]
    | tmul b b' => simp [antipode_mul_antidistrib, hpK _ b'.2, mul_assoc]
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, Bialgebra.comul_mul]
  clear hu
  induction (comul (R := k) a) with
  | add s t hs ht => simp only [mul_add, map_add, smul_add, hs, ht]
  | tmul c d =>
    rw [h1, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
    simp

/-- A triangular Hopf extension with kernel K⁺ H has K as right coinvariants. -/
theorem coinvariant_iff (gen : hull K = ⊤)
    {A : Type*} [Ring A] [Algebra k A] (f : H →ₐ[k] A) (hf : Function.Surjective f)
    (hsmall : ∀ y ∈ K, f y = algebraMap k A (counit (R := k) y))
    (hker : ∀ x, f x = 0 → x ∈ (K.toSubmodule ⊓ LinearMap.ker (counit (R := k))) *
      (⊤ : Submodule k H)) (x : H) :
    Algebra.TensorProduct.map (AlgHom.id k H) f (comul x) = x ⊗ₜ[k] 1 ↔ x ∈ K := by
  change f.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] 1 ↔ _
  constructor
  · intro hx
    obtain ⟨p, hp, hp1, hpK⟩ := exists_retraction hK gen
    let q := (toConv (antipode k (A := H)) * toConv p).ofConv
    have hqker (z : H) (hz : f z = 0) : q z = 0 := by
      refine Submodule.mul_induction_on (C := fun a => q a = 0) (hker _ hz) ?_ ?_
      · intro y hy b _
        unfold q
        rw [antipode_retraction hK p hpK y hy.1 b, show counit (R := k) y = 0 from hy.2,
          zero_smul]
      · intro a b ha hb
        rw [map_add, ha, hb, add_zero]
    obtain ⟨s, hs⟩ := f.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hf)
    have hqs : (q ∘ₗ s) ∘ₗ f.toLinearMap = q := LinearMap.ext fun a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
      refine hqker _ ?_
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs (f a)
    have eq : LinearMap.mul' k H (q.lTensor H (comul x)) = p x := by
      change (toConv (LinearMap.id : H →ₗ[k] H) * (toConv (antipode k (A := H)) * toConv p)) x = _
      rw [← mul_assoc, LinearMap.id_mul_antipode, one_mul]
    have q1 : q (s 1) = 1 := by
      have e : q (s (f 1)) = q 1 := LinearMap.congr_fun hqs 1
      rw [map_one] at e
      rw [e]
      simp [q, Algebra.TensorProduct.one_def, hp1]
    rw [← hqs, LinearMap.lTensor_comp_apply, hx, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, q1, LinearMap.mul'_apply, mul_one] at eq
    exact eq ▸ hp x
  · intro hx
    obtain ⟨u,hu⟩ := hK.comul_mem _ hx
    change Algebra.TensorProduct.map K.val K.val u = comul x at hu
    have h : f.toLinearMap.lTensor H (comul x) =
        TensorProduct.rid k H (counit.lTensor H (comul x)) ⊗ₜ[k] 1 := by
      rw [← hu]
      clear hu
      induction u with
      | add _ _ ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
      | tmul b b' =>
        simp [hsmall _ b'.2, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    rw [h]
    simp

end CatLib.HopfTriangular

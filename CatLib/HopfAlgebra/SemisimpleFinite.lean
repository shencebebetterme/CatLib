/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:54:39 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Maschke
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Finiteness from a normalized integral

For a left integral `t`, multiplication by `S(x)` in the first factor of
`Δ(t)` is multiplication by `x` in the second factor. Thus the first
legs always remain in a fixed finite-dimensional subspace. If `ε(t) = 1`
the resulting tensor determines the multiplier, so a semisimple Hopf
algebra with surjective antipode is finite-dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra HopfAlgebra TensorProduct WithConv

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "T" => H ⊗[k] H
local notation "Δ" => Bialgebra.comulAlgHom k H

/-- Move multiplication from one leg of the coproduct of a left integral
to the other. Convolving on the left by `S ⊗ 1` cancels the first leg of Δ. -/
theorem integral_comul_slide {t : H} (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    (x : H) : (antipode k x ⊗ₜ[k] 1) * comul (R := k) t = (1 ⊗ₜ[k] x) * comul (R := k) t := by
  let i : H →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] T := Algebra.TensorProduct.includeRight
  let u := toConv (i.toLinearMap.comp (antipode k))
  let a := toConv i.toLinearMap
  let b := toConv j.toLinearMap
  let d := toConv (Δ).toLinearMap
  have prod : a * b = d := by
    apply WithConv.ext
    apply LinearMap.ext
    intro y
    rw [← show (a * b) y = (a*b).ofConv y from rfl, (ℛ k y).convMul_apply]
    change ∑ r ∈ (ℛ k y).index, ((ℛ k y).left r ⊗ₜ[k] (1 : H)) *
      ((1 : H) ⊗ₜ[k] (ℛ k y).right r) = comul (R := k) y
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, (ℛ k y).eq]
  have cancel : u * a = 1 := by
    apply WithConv.ext
    have h := LinearMap.algHom_comp_convMul_distrib i
      (toConv (antipode k (A := H))) (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id, LinearMap.algHom_comp_convOne] at h
    exact h.symm
  have hd : u * d = b := by rw [← prod, ← mul_assoc, cancel, one_mul]
  have h (y : H) : d y * comul (R := k) t = (1 : WithConv (H →ₗ[k] T)) y * comul (R := k) t := by
    change (Δ) y * (Δ) t = algebraMap k T (counit y) * (Δ) t
    rw [← map_mul, ht y, map_smul, ← Algebra.smul_def]
    rfl
  change u x * comul (R := k) t = b x * comul (R := k) t
  rw [← hd]
  conv_lhs => rw [← mul_one u]
  rw [(ℛ k x).convMul_apply, (ℛ k x).convMul_apply, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [mul_assoc, mul_assoc, h]

/-- Surjectivity of the antipode lets the integral detect every left multiplier. -/
theorem finite_of_normalized_integral (hs : Function.Surjective (antipode k (A := H)))
    {t : H} (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    (hn : counit (R := k) t = 1) : FiniteDimensional k H := by
  let s := ℛ k t
  let W := Submodule.span k (s.left '' (s.index : Set (H × H)))
  let : FiniteDimensional k W :=
    FiniteDimensional.span_of_finite k (s.index.finite_toSet.image _)
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let r := W.subtype.comp p
  have hr (i) (hi : i ∈ s.index) : r (s.left i) = s.left i :=
    congrArg W.subtype (LinearMap.congr_fun hp
      (⟨s.left i, Submodule.subset_span (Set.mem_image_of_mem _ hi)⟩ : W))
  let v (x : H) := (x ⊗ₜ[k] (1 : H)) * comul (R := k) t
  have fix (x : H) : r.rTensor H (v x) = v x := by
    obtain ⟨y,rfl⟩ := hs x
    unfold v
    rw [integral_comul_slide ht y, ← s.eq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, hr i hi]
  let m : H →ₗ[k] H := antipode k
  let c := (LinearMap.mul' k H).comp (m.lTensor H)
  have detect (x : H) : c (v x) = x := by
    simp only [v, c, m, ← s.eq, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, LinearMap.comp_apply, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      mul_assoc]
    rw [← Finset.mul_sum, sum_mul_antipode_eq_algebraMap_counit s, hn, map_one, mul_one]
  let f : H →ₗ[k] (s.index → W) :=
    LinearMap.pi fun i => p.comp (LinearMap.mulRight k (s.left i.val))
  apply FiniteDimensional.of_injective f
  intro x y eq
  refine (detect x).symm.trans ((congrArg c ?_).trans (detect y))
  rw [← fix x, ← fix y]
  simp only [v, ← s.eq, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul]
  exact congrArg (fun z => W.subtype z ⊗ₜ[k] s.right i) (congrFun eq ⟨i,hi⟩)

/-- A semisimple Hopf algebra with surjective antipode is automatically
finite-dimensional. -/
theorem finite_of_semisimple [IsSemisimpleRing H]
    (hs : Function.Surjective (antipode k (A := H))) : FiniteDimensional k H := by
  obtain ⟨t, ht, hn⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  exact finite_of_normalized_integral hs ht hn

end CatLib

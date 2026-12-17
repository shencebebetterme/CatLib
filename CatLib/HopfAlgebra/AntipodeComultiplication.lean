/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # The antipode reverses the coproduct (§5.3.6) -/

@[expose] public section

namespace CatLib

open Coalgebra HopfAlgebra TensorProduct WithConv
open scoped TensorProduct

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- EGNO 5.3.6. Both sides are convolution inverses of the coproduct.
The coproduct is the convolution product of the two tensor-factor inclusions. -/
theorem comul_antipode_reverse :
    Coalgebra.comul ∘ₗ antipode k (A := H) =
      TensorProduct.map (antipode k) (antipode k) ∘ₗ
        (TensorProduct.comm k H H).toLinearMap ∘ₗ Coalgebra.comul := by
  let l : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let r : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  let i := toConv (LinearMap.id : H →ₗ[k] H)
  let s := toConv (antipode k (A := H))
  let L := l.convPostcomp (C := H)
  let R := r.convPostcomp (C := H)
  let delta := toConv (Coalgebra.comul (R := k) (A := H))
  have d : L i * R i = delta := by
    apply WithConv.ext
    change LinearMap.mul' k _ ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap ∘ₗ
      Coalgebra.comul = Coalgebra.comul
    have h : LinearMap.mul' k _ ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap = LinearMap.id := by
      ext x y
      simp [l, r, Algebra.TensorProduct.tmul_mul_tmul]
    rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]
  have rev : R s * L s = toConv (TensorProduct.map (antipode k) (antipode k) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap ∘ₗ Coalgebra.comul) := by
    apply WithConv.ext
    change LinearMap.mul' k _ ∘ₗ
      TensorProduct.map (r.toLinearMap ∘ₗ antipode k) (l.toLinearMap ∘ₗ antipode k) ∘ₗ _ = _
    have h : LinearMap.mul' k _ ∘ₗ TensorProduct.map (r.toLinearMap ∘ₗ antipode k) (l.toLinearMap ∘ₗ antipode k) =
        TensorProduct.map (antipode k) (antipode k) ∘ₗ (TensorProduct.comm k H H).toLinearMap := by
      ext x y
      simp [l, r, Algebra.TensorProduct.tmul_mul_tmul]
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  have hs : s * i = 1 := LinearMap.antipode_mul_id
  have left : (R s * L s) * delta = 1 := by
    rw [← d, mul_assoc, ← mul_assoc (L s), ← map_mul, hs, map_one, one_mul, ← map_mul, hs, map_one]
  apply WithConv.toConv_injective
  rw [← rev]
  exact (left_inv_eq_right_inv left (LinearMap.comul_right_inv (R := k) (C := H))).symm

end CatLib

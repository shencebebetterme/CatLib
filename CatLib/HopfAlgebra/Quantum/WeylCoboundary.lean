/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:03:08 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylTensorEvaluate

/-! # The simple-root factor as a coboundary

The reflection on a tensor product followed by the positive root factor
is the tensor of the reflections. The identity follows directly from the
integral divided-power coproduct and holds at roots of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset TensorProduct RootSeries
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι} {X Y : WeightModule D}
variable {a b : ι → ℤ} {x : X.obj.V} {y : Y.obj.V} (i : ι)

/-- On a pure tensor with integral characters the discrepancy between
the two reflections is the explicit inverse simple-root series. -/
theorem tensor_apply (hx : X.IntegralWeight a x) (hy : Y.IntegralWeight b y) :
    operator (tensor X Y) i (x ⊗ₜ[k] y) =
      (simpleRootFactor X Y i).symm (operator X i x ⊗ₜ[k] operator Y i y) := by
  let M := max (bound X Y i) (max (a i+cap X i).toNat (b i+cap Y i).toNat)
  have hm : a i+cap X i ≤ M := by unfold M; omega
  have hl : b i+cap Y i ≤ M := by unfold M; omega
  rw [tensor_expand i hx.proj hy.proj hm hl, sum_nonpositive,
    ← LinearEquiv.coe_coe (simpleRootFactor X Y i).symm, simpleRootFactor_symm,
    series_eq X Y i _ (show bound X Y i ≤ M by exact le_max_left _ _), LinearMap.sum_apply]
  · refine sum_congr rfl fun n _ => ?_
    rw [LinearMap.smul_apply, RootSeries.term, TensorProduct.map_tmul]
    exact leg_product i hx hy n
  · intro u hu
    rw [leg_positive i hx hu, zero_tmul, smul_zero]

theorem coboundary_tmul (hx : X.IntegralWeight a x) (hy : Y.IntegralWeight b y) :
    simpleRootFactor X Y i (operator (tensor X Y) i (x ⊗ₜ[k] y)) =
      operator X i x ⊗ₜ[k] operator Y i y := by
  rw [tensor_apply i hx hy, LinearEquiv.apply_symm_apply]

/-- The simple-root coboundary identity on arbitrary vectors. -/
theorem coboundary (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
    (v : X.obj.V ⊗[k] Y.obj.V) :
    simpleRootFactor X Y i (operator (tensor X Y) i v) =
      TensorProduct.map (operator X i) (operator Y i) v := by
  suffices e : (simpleRootFactor X Y i).toLinearMap.comp (operator (tensor X Y) i) =
      TensorProduct.map (operator X i) (operator Y i) from LinearMap.congr_fun e v
  apply (X.p.basis.tensorProduct Y.p.basis).ext
  rintro ⟨r,s⟩
  rw [Basis.tensorProduct_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
  exact coboundary_tmul i (hX (X.p.degree r) _ (by simp)) (hY (Y.p.degree s) _ (by simp))

/-- The positive root factor can be reconstructed solely from reflections. -/
theorem factor_eq (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
    (hXY : (tensor X Y).HasIntegralWeights) :
    (simpleRootFactor X Y i).toLinearMap =
      (TensorProduct.map (operator X i) (operator Y i)).comp
        (equiv (tensor X Y) i hXY).symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (equiv (tensor X Y) i hXY).surjective v
  exact (coboundary i hX hY w).trans
    (congrArg (TensorProduct.map (operator X i) (operator Y i))
      ((equiv (tensor X Y) i hXY).symm_apply_apply w).symm)

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl

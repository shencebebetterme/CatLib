/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:16:06 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.AntipodeCoalgebra
public import CatLib.HopfAlgebra.Coopposite

/-!
# The ordinary Hopf dual and the bidual evaluation pairing

For the duality in EGNO 7.18.14 we need the ordinary dual, whereas the
second factor of the double has reversed coproduct. Reversing that
coproduct once more gives the ordinary bialgebra. Its antipode is the
transpose of S, as in the canonical tensor calculation of §7.14.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "DD" => WithConv (Dual k D)

/-- The ordinary convolution dual reverses the coproduct of the second
factor in the quantum double. This instance is deliberately local. -/
@[instance_reducible] def dualBialgebra : Bialgebra k D := by
  letI := dualCopBialgebra k H
  exact inferInstanceAs (Bialgebra k (Coopposite D))

section Bialgebra
attribute [local instance] dualBialgebra

theorem dual_comul (f : D) : comul (R := k) f = dualComul k H f := by
  have e := dualCop_comul k H f
  change TensorProduct.comm k D D _ = _
  exact (congrArg (TensorProduct.comm k D D) e).trans
    ((TensorProduct.comm k D D).symm_apply_apply _)

/-- The ordinary dual Hopf algebra. This shares the convolution ring
and counit with the coopposite dual. -/
@[instance_reducible] def dualHopfAlgebra : HopfAlgebra k D where
  toBialgebra := dualBialgebra k H
  antipode := (dualAntipode k H).toLinearMap
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun φ => ?_
    change LinearMap.mul' k D ((dualAntipode k H).toLinearMap.rTensor D
      (comul (R := k) φ)) = algebraMap k D (φ.ofConv 1)
    rw [dual_comul, Algebra.algebraMap_eq_smul_one]
    exact (dualAntipode_laws k H φ).1
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun φ => ?_
    change LinearMap.mul' k D ((dualAntipode k H).toLinearMap.lTensor D
      (comul (R := k) φ)) = algebraMap k D (φ.ofConv 1)
    rw [dual_comul, Algebra.algebraMap_eq_smul_one]
    exact (dualAntipode_laws k H φ).2

end Bialgebra

attribute [local instance] dualHopfAlgebra

/-- The bidual identification with convolution wrappers on both dual spaces. -/
def bidual : H ≃ₗ[k] DD :=
  ((Module.evalEquiv k H).trans (WithConv.linearEquiv k (Dual k H)).dualMap).trans
    (WithConv.linearEquiv k (Dual k D)).symm

@[simp] theorem bidual_apply (x : H) (f : D) :
    (bidual k H x).ofConv f = f.ofConv x := rfl

/-- Evaluation carries multiplication in H to convolution on the bidual. -/
theorem bidual_mul (x y : H) : bidual k H (x * y) = bidual k H x * bidual k H y := by
  apply WithConv.ext
  apply LinearMap.ext
  intro f
  let r := ℛ k f
  rw [bidual_apply, r.convMul_apply, ← dualComul_apply k H f x y, ← dual_comul, ← r.eq]
  simp only [map_sum, LinearMap.sum_apply, dualPair_tmul, bidual_apply]

omit [FiniteDimensional k H] in
/-- The two one-dimensional pairings compute the convolution product. -/
theorem pair_comul (f g : D) (x : H) :
    FiniteDual.pair f.ofConv g.ofConv (comul (R := k) x) = (f * g).ofConv x := by
  rw [(ℛ k x).convMul_apply, ← (ℛ k x).eq]
  simp only [map_sum, FiniteDual.pair_tmul]

end CatLib.QuantumDouble

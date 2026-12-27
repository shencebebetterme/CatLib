/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:16:06 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.AntipodeCoalgebra

/-!
# The ordinary Hopf dual and the bidual evaluation pairing

For the duality in EGNO 7.18.14 we need the ordinary dual, whereas the
second factor of the double has reversed coproduct. Both structures
come from the same finite Hopf dual.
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

/-- The ordinary bialgebra structure on the convolution dual. -/
@[instance_reducible] def dualBialgebra : Bialgebra k D :=
  inferInstanceAs (Bialgebra k (Hopf.Dual k H))

/-- The ordinary Hopf algebra structure on the convolution dual. -/
@[instance_reducible] def dualHopfAlgebra : HopfAlgebra k D :=
  inferInstanceAs (HopfAlgebra k (Hopf.Dual k H))

attribute [local instance] dualHopfAlgebra

theorem dual_comul (f : D) : comul (R := k) f = dualComul k H f := rfl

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

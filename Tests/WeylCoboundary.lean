/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:04:14 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeylCoboundary

/-! # Reflection of a tensor product and the positive simple-root factor -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CatLib.QuantumGroup.Lusztig.WeightModule
open scoped TensorProduct
noncomputable section
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
  {X Y : WeightModule D} (i : ι)

example {x : X.obj.V} {y : Y.obj.V} {a b : ι → ℤ}
    (hx : X.IntegralWeight a x) (hy : Y.IntegralWeight b y) :
    simpleRootFactor X Y i (Weyl.operator (X.tensor Y) i (x ⊗ₜ[k] y)) =
      Weyl.operator X i x ⊗ₜ[k] Weyl.operator Y i y :=
  Weyl.coboundary_tmul i hx hy

example (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
    (v : X.obj.V ⊗[k] Y.obj.V) :
    simpleRootFactor X Y i (Weyl.operator (X.tensor Y) i v) =
      TensorProduct.map (Weyl.operator X i) (Weyl.operator Y i) v :=
  Weyl.coboundary i hX hY v

#print axioms Weyl.tensor_expand
#print axioms Weyl.leg_product
#print axioms Weyl.tensor_apply
#print axioms Weyl.coboundary
#print axioms Weyl.factor_eq

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:48:22 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleEmbedding
public import CatLib.HopfAlgebra.Quantum.Factorizability

/-! # Contraction of a product is convolution on the dual

The coproduct on the dual in the convention of FGS §5 is transposed
multiplication with the original order of the two inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
open QuasitriangularStructure
attribute [local instance] hopfCop reverseHopf
local notation "T" => H ⊗[k] H

/-- Contraction against the first tensor leg, on the dual in the
convention of the double. -/
def leg (t : T) : (A) →ₗ[k] H :=
  firstLeg t ∘ₗ (WithConv.linearEquiv k (Module.Dual k H)).toLinearMap

local notation "L" => leg k H

omit [FiniteDimensional k H] in
theorem leg_apply (t : T) (f : A) : L t f = firstLeg t (show D from f).ofConv := rfl

omit [FiniteDimensional k H] in
@[simp] theorem leg_tmul (x y : H) (f : A) :
    L (x ⊗ₜ[k] y) f = f.ofConv (Coopposite.of x) • y := rfl

omit [FiniteDimensional k H] in
theorem leg_add (t u : T) : L (t+u) = L t + L u := by
  ext f
  rw [LinearMap.add_apply, leg_apply, leg_apply, leg_apply, map_add, LinearMap.add_apply]

theorem leg_pair (x y z w : H) (f : A) :
    TensorProduct.map (L (x ⊗ₜ[k] y)) (L (z ⊗ₜ[k] w)) (comul (R := k) f) =
      f.ofConv (Coopposite.of (x * z)) • (y ⊗ₜ[k] w) := by
  rw [← reverse_comul]
  generalize comul (R := k) f = t
  induction t with
  | tmul g h =>
    rw [TensorProduct.map_tmul, leg_tmul, leg_tmul, dualPair_tmul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_smul, ha, hb]

/-- Multiplication in the tensor square models convolution. -/
theorem leg_mul (t u : T) : toConv (L (t * u)) = toConv (L t) * toConv (L u) := by
  let s : Semiring (WithConv ((A) →ₗ[k] H)) := inferInstance
  induction t with
  | add a b ha hb => rw [add_mul, leg_add, leg_add, toConv_add, toConv_add, s.right_distrib, ha, hb]
  | tmul a b =>
    induction u with
    | add c d hc hd => rw [mul_add, leg_add, leg_add, toConv_add, toConv_add, s.left_distrib, hc, hd]
    | tmul c d =>
      refine WithConv.ext (LinearMap.ext fun f => ?_)
      rw [LinearMap.convMul_apply, ofConv_toConv, ofConv_toConv, ofConv_toConv, leg_pair,
        Algebra.TensorProduct.tmul_mul_tmul, leg_tmul, map_smul, LinearMap.mul'_apply]

end CatLib.DavydovYetter.Hopf

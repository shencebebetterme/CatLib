/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:17:33 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.IntegralContraction
public import CatLib.HopfAlgebra.QuantumDouble.Product
public import CatLib.HopfAlgebra.IntegralPairing

/-!
# Integrals in the quantum double

Multiply a left integral of H by one of its convolution dual, in that order.
Under the cyclic identity of EGNO 7.18.14, both subalgebras act on this
product through the counit. The ordered normal form then proves invariance
under the entire double, carrying out (7.62)–(7.63) inside the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

variable {I : H}

/-- The action of the dual subalgebra on the product of the two integrals.
On the right the dual integral absorbs the middle functional in (7.62). -/
theorem ofDual_mul_integral {L : D} (rot : comul (R := k) I = integralRotation k H (comul (R := k) I))
    (hL : L ∈ leftIntegrals (IntegralPairing.dualCounit k H)) (f : D) :
    ofDual k H f * (ofAlgebra k H I * ofDual k H L) =
      f.ofConv 1 • (ofAlgebra k H I * ofDual k H L) := by
  have absorb (g : D) : g * L = g.ofConv 1 • L := hL g
  let r := ℛ k I
  let s (i : _) := ℛ k (r.left i)
  let d := (LinearMap.mulRight k (ofDual k H L)) ∘ₗ (ofAlgebra k H).toLinearMap
  have hd (x : H) : d x = ofAlgebra k H x * ofDual k H L := rfl
  have h := congrArg d (integral_contraction k H f.ofConv I rot r s)
  simp only [map_sum, map_smul] at h
  simp only [hd] at h
  rw [← mul_assoc, cross_relation_repr k H f I r s]
  simp only [map_sum, Finset.sum_mul, ordered_eq_mul, mul_assoc, ← map_mul (ofDual k H),
    absorb, translateDual_apply, mul_one, map_smul, mul_smul_comm]
  exact h

/-- The ordered product is a left integral whenever the first factor is a
left integral satisfying cyclicity and the second is a dual left integral. -/
theorem leftIntegral_of_rotation {L : D} (hI : I ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    (rot : comul (R := k) I = integralRotation k H (comul (R := k) I))
    (hL : L ∈ leftIntegrals (IntegralPairing.dualCounit k H)) :
    ofAlgebra k H I * ofDual k H L ∈
      leftIntegrals (Bialgebra.counitAlgHom k (reconstructed k H)) := by
  intro x
  obtain ⟨t, rfl⟩ := (ordered_bijective k H).surjective x
  change ordered k H t * _ = counit (R := k) (ordered k H t) • _
  induction t with
  | add a b ha hb => rw [map_add, add_mul, ha, hb, map_add, add_smul]
  | tmul a f =>
    have aug : counit (R := k) (ofDual k H f) = f.ofConv 1 := counit_ofDualLinear k H f
    rw [ordered_eq_mul, mul_assoc, ofDual_mul_integral k H rot hL, mul_smul_comm,
      ← mul_assoc, ← map_mul, hI, map_smul, smul_mul_assoc, Bialgebra.counit_mul,
      counit_ofAlgebra, aug, mul_smul, smul_comm]
    rfl

/-- The augmentation of the double integral is the product of the original
augmentations. In particular normalized integrals give a normalized integral. -/
theorem counit_integral_product (I : H) (L : D) :
    counit (R := k) (ofAlgebra k H I * ofDual k H L) = counit (R := k) I * L.ofConv 1 := by
  rw [Bialgebra.counit_mul, counit_ofAlgebra]
  exact congrArg (counit (R := k) I * ·) (counit_ofDualLinear k H L)

end CatLib.QuantumDouble

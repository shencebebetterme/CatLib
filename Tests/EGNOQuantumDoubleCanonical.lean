/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:11:06 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Canonical

/-! EGNO 7.14.3–4. Check the two antipode conventions and both inverse formulas. -/

open CatLib.QuantumDouble HopfAlgebra WithConv Module
open scoped TensorProduct RingTheory.LinearMap

universe u v w

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)

example (ι : Type w) [Fintype ι] (b : Basis ι k H) :
    IsUnit (∑ i, b i ⊗ₜ[k] toConv (b.coord i)) := by
  rw [← canonical_eq_sum k H b]
  exact (canonical k H).isUnit

example :
    TensorProduct.map (antipode k) LinearMap.id (canonical k H).val * (canonical k H).val = 1 := by
  rw [← canonical_inv_left]
  exact (canonical k H).inv_val

example :
    (canonical k H).val *
      TensorProduct.map LinearMap.id (dualCopAntipode k H).symm.toLinearMap (canonical k H).val =
      1 := by
  rw [← canonical_inv_right]
  exact (canonical k H).val_inv

example (φ : D) (x : H) :
    ((dualCopAntipode k H).symm φ).ofConv x = φ.ofConv (antipode k x) := rfl

example (φ : D) (x y : H) :
    dualPair k H (dualCopComul k H φ) (x ⊗ₜ[k] y) = φ.ofConv (y * x) :=
  dualCopComul_apply k H φ x y

example (a x : H) (φ : D) :
    (convEquiv k H (a ⊗ₜ[k] φ)).ofConv x = φ.ofConv x • a := rfl

#print axioms CatLib.QuantumDouble.convEquiv
#print axioms CatLib.QuantumDouble.dualAntipode_laws
#print axioms CatLib.QuantumDouble.dualCopAntipode_laws
#print axioms CatLib.QuantumDouble.canonical
#print axioms CatLib.QuantumDouble.canonical_eq_sum
#print axioms CatLib.QuantumDouble.canonical_inv_left
#print axioms CatLib.QuantumDouble.canonical_inv_right

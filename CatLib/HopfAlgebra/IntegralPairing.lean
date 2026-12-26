/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:16:48 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralLines
public import CatLib.HopfAlgebra.QuasiRep.CharacterCover
public import CatLib.HopfAlgebra.QuantumDouble.AntipodeCoalgebra

/-! # Integrals of a finite-dimensional Hopf algebra and its dual

The Hopf-module calculation gives a line of left integrals over the
original field. Applying the same result to the convolution algebra
with reversed coproduct gives a nonzero integral in the dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing

open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "ε" => Bialgebra.counitAlgHom k H

/-- The augmentation of the convolution algebra is evaluation at the unit.
The coproduct on the dual plays no role in this definition. -/
def dualCounit : D →ₐ[k] k :=
  letI := QuantumDouble.dualCopHopfAlgebra k H
  Bialgebra.counitAlgHom k D

@[simp] theorem dualCounit_apply (f : D) : dualCounit k H f = f.ofConv 1 := rfl

/-- Every finite-dimensional Hopf algebra has a nonzero left integral. -/
theorem exists_leftIntegral : ∃ I ∈ leftIntegrals ε, I ≠ 0 := by
  obtain ⟨I, hi, h0, _⟩ := (left_line k H).2
  exact ⟨I, hi, h0⟩

/-- The same argument applied to the dual with reversed coproduct. Its
multiplication and counit are those of the usual convolution algebra. -/
theorem exists_dual_leftIntegral : ∃ L ∈ leftIntegrals (dualCounit k H), L ≠ 0 := by
  let := QuantumDouble.dualCopHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  exact exists_leftIntegral k D

end CatLib.IntegralPairing

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Drinfeld double of the algebra of a finite group: its Drinfeld element is a ribbon element,
and the monodromy does not commute with the R-matrix when the group is not commutative.
-/
public import CatLib.HopfAlgebra.Antipode.Involutive
public import CatLib.HopfAlgebra.DoubleInduction
public import CatLib.HopfAlgebra.Ribbon.Laws

@[expose] public section
/-! # The double of a finite group is a ribbon Hopf algebra -/

open TensorProduct

namespace Hopf

namespace DrinfeldDouble

section General

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- If the square of the antipode of `H` is the identity, so is the square of the antipode of
the Drinfeld double. -/
theorem antipode_antipode_of_involutory
    (hS : ∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) = h)
    (z : DrinfeldDouble k H) : HopfAlgebra.antipode k (HopfAlgebra.antipode k z) = z := by
  have hT : ∀ h : H, antipodeInv k H h = HopfAlgebra.antipode k h := fun h => by
    conv_lhs => rw [← hS h]
    exact antipodeInv_antipode k H _
  have hTT : ∀ f : Dual k H,
      dualPrecomp k (antipodeInv k H) (dualPrecomp k (antipodeInv k H) f) = f := fun f => by
    refine Dual.ext fun y => ?_
    rw [dualPrecomp_apply, dualPrecomp_apply, hT, hT, hS]
  refine induction_inl_mul_inr k H (p := fun z => HopfAlgebra.antipode k
    (HopfAlgebra.antipode k z) = z) ?_ ?_ ?_ z
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro f h
    rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, antipode_def,
      antipode_inl, antipode_inl, antipode_inr, antipode_inr, hTT, hS]

end General

end DrinfeldDouble

end Hopf

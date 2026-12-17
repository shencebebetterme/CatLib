/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:40:00 +08:00
-/
import CatLib.HopfAlgebra.Heisenberg.Multiplication

/-! EGNO 7.10.7(ii), with no restriction on the characteristic or universes. -/

noncomputable section
open CatLib CatLib.HeisenbergDouble Coalgebra WithConv
open scoped TensorProduct RingTheory.LinearMap

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example : HeisenbergDouble k H ≃ₐ[k] Module.End k (Module.Dual k H) := endEquiv k H

example : Module.Dual k H ⊗[k] H ≃ₗ[k] HeisenbergDouble k H := linearEquiv k H

example : FiniteDimensional k (HeisenbergDouble k H) := inferInstance

example (φ : Module.Dual k H) (h : H) (ψ : Module.Dual k H) (x : H)
    {ι : Type*} (r : Coalgebra.Repr k x ι) :
    endEquiv k H (HeisenbergDouble.tmul φ h) ψ x =
      ∑ i ∈ r.index, φ (r.left i) * ψ (r.right i * h) :=
  endEquiv_tmul_apply k H φ h ψ x r

example (φ ψ : Module.Dual k H) (h t : H) {ι : Type*} (r : Coalgebra.Repr k h ι) :
    HeisenbergDouble.tmul φ h * HeisenbergDouble.tmul ψ t =
      ∑ i ∈ r.index, HeisenbergDouble.tmul
        (toConv φ * toConv (ψ.comp (LinearMap.mulRight k (r.left i)))).ofConv (r.right i * t) :=
  tmul_mul_tmul_of_comul k H φ h ψ t r

#print axioms twistEnd_antipode
#print axioms tensorEndEquiv_tmul
#print axioms endEquiv
#print axioms linearEquiv
#print axioms endEquiv_tmul_apply
#print axioms tmul_counit_one
#print axioms translate_mul
#print axioms tmul_mul_tmul_of_comul

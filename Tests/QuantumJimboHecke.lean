/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:46:57 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.JimboHecke

open CatLib CatLib.QuantumGroup Braid BraidGroup HeckeAlgebra
open scoped TensorProduct
attribute [local instance] invertibleOne
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommRing k] (q : kˣ) (N n : ℕ)

example (i : Fin (n-1)) :
    (jimboOperator q N n i - (q : k) • 1) *
      (jimboOperator q N n i + ((q⁻¹ : kˣ) : k) • 1) = 0 :=
  jimboOperator_quadratic q N n i

example (ρ : HeckeAlgebra k ((q : k) - ((q⁻¹ : kˣ) : k)) 1 n →ₐ[k]
    Module.End k (⨂[k]^n (Fin N → k)))
    (h : ∀ i, ρ (HeckeAlgebra.braid _ 1 n (σ i)) =
      TensorPower.adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)) :
    ρ = jimboHecke q N n :=
  (jimboRMatrix_hecke q N n).1.unique h (jimboHecke_generator q N n)

example : IsUnit (jimboOperator (1 : kˣ) N 2 0) := jimboOperator_isUnit _ _ _ _

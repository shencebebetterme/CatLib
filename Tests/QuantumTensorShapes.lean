/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:34:41 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.SchurWeyl.ShapeSupport

noncomputable section
open CatLib CatLib.HeckeAlgebra CatLib.HeckeAlgebra.Seminormal CatLib.QuantumSchurWeyl
open scoped DirectSum TensorProduct

variable {k : Type*} [Field k] (q : kˣ) (N n : ℕ)
  (hg : IsGeneric ((q : k) * q))

example : (⨂[k]^n (Fin N → k)) ≃ₗ[k]
    ⨁ μ : Shapes N n, schurSpace q hg μ ⊗[k] Specht hg μ.1 :=
  schurWeylSplit q hg N n

example (μ : Shapes N n) : Nontrivial (schurSpace q hg μ) := schurSpace_nontrivial q hg μ

example (x : HeckeAlgebra k ((q : k) * q - 1) ((q : k) * q) n) :
    squareAction q N n x = 0 ↔ ∀ μ : YD n, μ.1.colLen 0 ≤ N → yrep hg μ x = 0 := by
  rw [← (map_eq_zero_iff _ (toWords k N n).injective), toWords_squareAction]
  exact rep_eq_zero_iff_specht hg (q : k) rfl x

#print axioms CatLib.HeckeAlgebra.Seminormal.rep_eq_zero_iff_specht
#print axioms CatLib.QuantumSchurWeyl.schurWeylSplit_apply
#print axioms CatLib.QuantumSchurWeyl.schurSpace_extend

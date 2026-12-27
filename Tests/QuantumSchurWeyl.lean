/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:03:45 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.GLHecke

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.GL Hopf
open scoped TensorProduct
attribute [local instance] invertibleOne

variable {k : Type*} [Field k] (q : kˣ) (m n : ℕ) (ok : (q:k) ≠ (q:k)⁻¹)
local notation "t" => ((q : k) - ((q⁻¹ : kˣ) : k))
local notation "ρ" => tensorPowerRep (vectorRep q m ok) n

example :
    (∃ π : HeckeAlgebra k t 1 n →ₐ[k] Module.End k (⨂[k]^n (Fin (m+1) → k)),
      (∀ i, π (HeckeAlgebra.braid t 1 n (Braid.BraidGroup.σ i)) =
        TensorPower.adjacentOperator k (Fin (m+1) → k) n i (jimboRMatrix q (m+1))) ∧
      ∀ x h, Commute (ρ x) (π h)) ∧
    ∀ i, IsRepHom ρ ρ (jimboOperator q (m+1) n i) :=
  ⟨⟨_, jimboHecke_generator q (m+1) n, hecke_gl_commute q m n ok⟩,
    isRepHom_jimboOperator q m n ok⟩

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:03:45 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.GLHecke
import CatLib.HopfAlgebra.Quantum.SchurWeyl.HighestWeight

section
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

end

noncomputable section
open CategoryTheory CatLib CatLib.HeckeAlgebra.Seminormal CatLib.QuantumGroup.GL
open CatLib.QuantumSchurWeyl
open scoped DirectSum TensorProduct

variable {k : Type*} [Field k] (q : kˣ) (m n : ℕ) (h : ∀ d : ℕ, 0 < d → (q:k)^d ≠ 1)

local notation "ok" => admissible q.ne_zero h
local notation "hg" => isGeneric_mul_self q.ne_zero h

example (μ : Shapes (m+1) n) :
    IsHighestWeight q ok (fun j => (μ.1.1.rowLen j : ℤ)) (schurModule q ok hg μ) :=
  schurModule_highest q ok hg h μ

example (μ : Shapes (m+1) n) (X : Hopf.FDRep k (AlgebraOf q m ok))
    (hx : IsHighestWeight q ok (fun j => (μ.1.1.rowLen j : ℤ)) X) :
    Nonempty (X ≅ schurModule q ok hg μ) :=
  schurModule_unique q ok hg h μ X hx

example :
    (∀ μ : Shapes (m+1) n, Hopf.IsIrreducibleRep (schurSpecht q ok hg μ).ρ) ∧
      Pairwise fun μ ν : Shapes (m+1) n => IsEmpty (schurSpecht q ok hg μ ≅ schurSpecht q ok hg ν) :=
  schurSpecht_simple_pairwise q ok hg h

example :
    ∃ e : (⨂[k]^n (Fin (m+1) → k)) ≃ₗ[k] ⨁ μ : Shapes (m+1) n, (schurSpecht q ok hg μ).V,
      ∀ x v μ, e (jointAction q m n ok x v) μ = (schurSpecht q ok hg μ).ρ x (e v μ) :=
  schurWeyl_decomposition q m n ok hg

#print axioms CatLib.QuantumGroup.GL.schurModule_highest
#print axioms CatLib.QuantumGroup.GL.schurModule_unique
#print axioms CatLib.QuantumGroup.GL.schurSpecht_simple_pairwise
#print axioms CatLib.QuantumGroup.GL.schurWeyl_decomposition

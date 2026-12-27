/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:15:47 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.SchurWeyl.DoubleCentralizer

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.GL Hopf
open scoped TensorProduct

variable {k : Type*} [Field k] (q : kˣ) (m n : ℕ) (ok : (q:k) ≠ (q:k)⁻¹)
  (h : ∀ d : ℕ, 0 < d → (q:k) ^ d ≠ 1)
local notation "π" => tensorPowerRep (vectorRep q m ok) n
local notation "ρ" => jimboHecke q (m+1) n
local notation "V" => Module.End k (⨂[k]^n (Fin (m+1) → k))

example : (π).range = Algebra.adjoin k (π '' generators q m ok) :=
  range_tensorPower q m n ok

example : (ρ).range = Algebra.adjoin k (Set.range (jimboOperator q (m+1) n)) :=
  jimboHecke_range q (m+1) n

include h in
example : (ρ).range = Subalgebra.centralizer k ((π).range : Set V) ∧
    (π).range = Subalgebra.centralizer k ((ρ).range : Set V) :=
  hecke_gl_double_centralizer q m n h

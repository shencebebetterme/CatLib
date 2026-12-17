/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:53:42 +08:00
-/
import CatLib.Modular.WZW.TypeBVector

/-! # Multiplicity and character of the odd orthogonal vector representation -/

open CatLib CatLib.WZW CatLib.WZW.TypeB
noncomputable section
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.B n hn

example : Function.Injective (vector hn hk).alcoveModule.p.degree :=
  vector_degree_injective hn hk

example (x : Fin n → ℤ) :
    x ∈ Set.range (vector hn hk).alcoveModule.p.degree ↔ x = 0 ∨ ∃ j, x = step j :=
  vector_degree_iff hn hk x

example (b : Fin n → ℕ) :
    (T).probeValue k (vector hn hk).integrableModule b = 1 + ∑ j, y hn k b j :=
  vector_probe hn hk b

#print axioms Weight.extremal_index
#print axioms vector_zero_index
#print axioms vector_probe

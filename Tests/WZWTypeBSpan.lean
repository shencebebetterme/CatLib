/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:52:43 +08:00
-/
import CatLib.Modular.WZW.TypeBTriangular
import CatLib.Modular.WZW.TypeBSpan

/-! # Odd orthogonal exterior labels and probes -/

open CatLib CatLib.WZW CatLib.WZW.TypeB
noncomputable section
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => DynkinType.B n hn

example (r : ℕ) (hr : r ≤ n) :
    ∃ c : Fin r → ℂ, ∀ b : Weight (T) k, (exterior hn hk r).actualCharacter b =
      (T).character k (exterior hn hk r).val b +
        ∑ i, c i * (T).character k (exterior hn hk i.val).val b :=
  exterior_triangular hn hk r hr

example (r : ℕ) (hr : r ≤ n) :
    (fun b => elementary hn k b r) ∈ Submodule.span ℂ (Set.range (fun j : Fin (r+1) =>
      (T).probeValue k (exterior hn hk j.val).integrableModule)) :=
  elementary_mem hn hk r hr

#print axioms exterior_triangular
#print axioms elementary_mem

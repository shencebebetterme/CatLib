/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:41:15 +08:00
-/
import CatLib.Modular.WZW.TypeDTriangular
import CatLib.Modular.WZW.TypeDSpan

/-! # The two top columns and the signed subset probes in type D -/

open CatLib CatLib.WZW CatLib.WZW.TypeD
noncomputable section
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => DynkinType.D n hn

example (r : ℕ) (hr : r ≤ n) :
    ∃ c : Fin (r-1) → ℂ, ∀ b : Weight (T) k, (exterior hn hk r).actualCharacter b =
      (T).character k (exterior hn hk r).val b +
        ∑ i, c i * (T).character k (exterior hn hk i.val).val b :=
  exterior_triangular hn hk r hr

example :
    ∃ c : Fin (n-1) → ℂ, ∀ b : Weight (T) k, (opposite hn hk).actualCharacter b =
      (T).character k (opposite hn hk).val b +
        ∑ i, c i * (T).character k (exterior hn hk i.val).val b :=
  opposite_triangular hn hk

example (r : ℕ) (hr : r ≤ n) :
    (fun b => elementary hn k b r) ∈ Submodule.span ℂ (Set.range (fun j : Fin (r+1) × Bool =>
      (T).probeValue k (column hn hk j.1.val j.2).integrableModule)) :=
  elementary_mem hn hk r hr

#print axioms column_triangular
#print axioms opposite_triangular
#print axioms elementary_mem

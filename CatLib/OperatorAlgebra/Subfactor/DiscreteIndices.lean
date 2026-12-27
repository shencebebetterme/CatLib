/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.Subfactor

@[expose] public section
/-! # Jones indices in the discrete series

Wenzl's tower for two rows gives a hyperfinite realization of every
nontrivial Jones index below four. The endpoint one is the identity
inclusion of any one of these factors. -/

open scoped ENNReal Real
open CatLib.HeckeAlgebra.Wenzl

namespace VonNeumannAlgebra

universe u

/-- The two-row construction at order `n`. -/
theorem exists_hyperfinite_of_four_le (n : ℕ) (hn : 4 ≤ n) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ N.IsHyperfinite ∧ M.IsHyperfinite ∧
        jonesIndex N M = ENNReal.ofReal (4 * Real.cos (π / n) ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  have hl : 3 ≤ n := by omega
  have ht := limitTrace_markov hl (by decide : 1 ≤ 2) (by omega)
  obtain ⟨H, _, _, _, _, _, M, N, _, _, _, hM, hMf, _, hle, hN, hNf, hd⟩ :=
    exists_gns_subfactor.{u} hl le_rfl hn ht.1 ht.2
  have hs : Real.sin (π/n) ≠ 0 := by
    simpa [CatLib.SlTwo.Height.sn] using (CatLib.SlTwo.Height.sn_pos (n := n) (a := 1)
      (by omega) (by omega)).ne'
  refine ⟨H, _, _, _, N, M, hN, hM, hle, hNf, hMf, hd.trans (congrArg ENNReal.ofReal ?_)⟩
  rw [Nat.cast_two, show π * 2 / n = 2 * (π/n) by ring, Real.sin_two_mul]
  field_simp
  ring

/-- All indices in the discrete series occur for hyperfinite factors of type II₁. -/
theorem exists_hyperfinite_discrete_index (n : ℕ) (hn : 3 ≤ n) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ N.IsHyperfinite ∧ M.IsHyperfinite ∧
        jonesIndex N M = ENNReal.ofReal (4 * Real.cos (π / n) ^ 2) := by
  rcases hn.eq_or_lt with rfl | h
  · obtain ⟨H, _, _, _, _, M, _, hM, _, _, hMf, _⟩ := exists_hyperfinite_of_four_le.{u} 4 le_rfl
    exact ⟨H, _, _, _, M, M, hM, hM, le_rfl, hMf, hMf, by
      rw [jonesIndex_self hM.2.2, Nat.cast_ofNat, Real.cos_pi_div_three]
      norm_num⟩
  exact exists_hyperfinite_of_four_le n h

end VonNeumannAlgebra

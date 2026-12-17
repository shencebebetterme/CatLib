/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:48:32 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorAction
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-! # Schur's lemma on the alcove and nonvanishing of quantum dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix QuantumSL2Generator Weight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)

include hq in
/-- Distinct highest weights have no nonzero intertwiner. -/
theorem disjoint (a b : Weight) (hne : a ≠ b)
    (m : Matrix (BasisIndex a) (BasisIndex b) k)
    (h : ∀ g, action q a g * m = m * action q b g) : m = 0 := by
  have hf := fourth hq
  have he := h E
  have hs := h F
  have ht := h K
  clear h
  cases a <;> cases b <;> try contradiction
  all_goals
    simp [← Matrix.ext_iff, Matrix.mul_apply, action, torus, BasisIndex, highest,
      Fin.forall_fin_succ, Fin.sum_univ_succ] at he hs ht ⊢
    grind

include hq in
theorem schur (a : Weight) (m : Matrix (BasisIndex a) (BasisIndex a) k)
    (h : ∀ g, action q a g * m = m * action q a g) :
    m = m 0 0 • (1 : Matrix (BasisIndex a) (BasisIndex a) k) := by
  have hf := fourth hq
  have he := h E
  have hs := h F
  clear h
  cases a <;>
    simp [← Matrix.ext_iff, Matrix.mul_apply, action, BasisIndex, highest, Fin.forall_fin_succ,
      Fin.sum_univ_succ] at he hs
  all_goals simp [← Matrix.ext_iff, BasisIndex, highest, Fin.forall_fin_succ]
  · exact ⟨hs.1.symm, he.1.1, he.1.2⟩
  · have d : q - q^3 ≠ 0 := by grind
    obtain ⟨⟨h₀₁,h₀₂⟩,⟨h₀₀,_,_⟩,_,_,h₁₂⟩ := hs
    obtain ⟨⟨h₁₀,_,_⟩,⟨h₂₀,_,h₂₂⟩,_,h₂₁⟩ := he
    exact ⟨⟨h₀₁.symm, h₀₂.resolve_right d⟩, ⟨h₁₀.resolve_left d,h₀₀.symm,h₁₂.resolve_left d⟩,
      h₂₀,h₂₁.symm,h₂₂.trans h₀₀.symm⟩

include hq in
theorem quantumDimension_ne_zero (a : Weight) : trace (action q a K) ≠ 0 := by
  have hf := fourth hq
  cases a <;> simp [trace, BasisIndex, highest, Fin.sum_univ_succ, action, torus]
  grind

end CatLib.VerlindeTwo

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:48:32 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.DividedPowers
public import CatLib.HopfAlgebra.Quantum.SL2.WeylSchur

/-! # Schur's lemma on the alcove and nonvanishing of quantum dimensions

The torus separates all weights of two single alcove modules. Hence an
ordinary intertwiner respects the integer grading, and the Weyl-module
Schur lemmas apply without additional assumptions on the intertwiner.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
open Matrix QuantumSL2Generator Weight

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)

/-- On single alcove modules the ordinary generators detect all divided intertwiners. -/
theorem dividedIntertwines_of_action {a b : Weight}
    {m : Matrix (BasisIndex a) (BasisIndex b) k}
    (h : ∀ g, action q a g * m = m * action q b g) :
    DividedIntertwines (dividedAction hq a) (dividedAction hq b) m where
  basic := h
  powers d n := normalizedPower_intertwines _ (h d.gen) n
  weights i j hij := by
    have e := congrArg (fun M => M i j) (h K)
    rw [action_K_diagonal hq, action_K_diagonal hq, diagonal_mul, mul_diagonal,
      mul_comm (m i j)] at e
    have he := mul_right_cancel₀ hij e
    -- Tensoring by the vacuum adds zero to the weight.
    have hw : pairWeight a vacuum (i, 0) = basisWeight a i := by
      simp [pairWeight, basisWeight, highest]
    rw [← hw] at he
    exact hw.symm.trans (pairWeight_eq_of_zpow_eq hq he)

include hq in
/-- Distinct highest weights have no nonzero intertwiner. -/
theorem disjoint (a b : Weight) (hne : a ≠ b)
    (m : Matrix (BasisIndex a) (BasisIndex b) k)
    (h : ∀ g, action q a g * m = m * action q b g) : m = 0 := by
  have hab : highest a ≠ highest b := by cases a <;> cases b <;> simp_all [highest]
  have hi := dividedIntertwines_of_action hq h
  rw [dividedAction_eq_weyl, dividedAction_eq_weyl] at hi
  exact Weyl.disjoint _ (string_nonzero hq a) (string_nonzero hq b) hab m hi

include hq in
theorem schur (a : Weight) (m : Matrix (BasisIndex a) (BasisIndex a) k)
    (h : ∀ g, action q a g * m = m * action q a g) :
    m = m 0 0 • (1 : Matrix (BasisIndex a) (BasisIndex a) k) := by
  have hi := dividedIntertwines_of_action hq h
  rw [dividedAction_eq_weyl] at hi
  obtain ⟨r, hr⟩ := Weyl.scalar _ (string_nonzero hq a) m hi
  rw [hr]
  simp

include hq in
theorem quantumDimension_ne_zero (a : Weight) : trace (action q a K) ≠ 0 := by
  rw [action_eq_weyl hq, Weyl.quantum_dimension _ (parameter_ne_inv hq)]
  have h := quantumInteger_ne_zero hq (j := highest a + 1) (by omega)
    (by have := highest_le_two a; omega)
  simpa using h

end CatLib.VerlindeTwo

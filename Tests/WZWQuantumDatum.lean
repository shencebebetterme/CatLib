/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:29:10 +08:00
-/
import CatLib.Modular.WZW.QuantumDatum

/-! # WZW quantum parameter and the Cartan orientation -/

open CatLib CatLib.WZW

noncomputable example (t : DynkinType) (k : ℕ) :
    HopfAlgebra ℂ (QuantumGroup.U (t.quantumDatum k)) := inferInstance

-- The off-diagonal entry on the short-root row has absolute value D.
example (k : ℕ) : ((DynkinType.B 3).quantumDatum k).A 2 1 = -2 := rfl
example (k : ℕ) : ((DynkinType.C 3).quantumDatum k).A 1 2 = -2 := rfl
example (k : ℕ) : (DynkinType.G₂.quantumDatum k).A 1 0 = -3 := rfl
example (k : ℕ) : (DynkinType.F₄.quantumDatum k).A 2 1 = -2 := rfl

example (k : ℕ) : orderOf (((DynkinType.A 1).q k : ℂ) ^ 2) = k + 2 := by
  rw [DynkinType.orderOf_q_sq, DynkinType.dualCoxeter_A]
  exact one_mul _

example (k : ℕ) :
    orderOf (((DynkinType.G₂.quantumDatum k).param 0 : ℂ) ^ 2) = k + 4 := by
  exact (DynkinType.G₂.orderOf_param_sq k 0).trans (one_mul _)

example (k : ℕ) :
    orderOf (((DynkinType.G₂.quantumDatum k).param 1 : ℂ) ^ 2) = 3 * (k + 4) :=
  DynkinType.G₂.orderOf_param_sq k 1

example (k : ℕ) :
    quantumInteger ℂ ((DynkinType.B 3).quantumDatum k |>.param 2) ↑(2 * (k + 5)) = 0 :=
  ((DynkinType.B 3).quantumInteger_eq_zero_iff k 2 _).mpr (dvd_refl _)

#print axioms DynkinType.quantumDatum
#print axioms DynkinType.orderOf_param_sq
#print axioms DynkinType.quantumInteger_eq_zero_iff

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:49:59 +08:00
-/
import CatLib.OperatorAlgebra.Subfactor.Tower.Finite

open CatLib CatLib.Subfactor
open scoped ENNReal

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}
  {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

example (h : IsJonesTower N M T e tr) (i : ℕ) :
    (Module.finrank ℂ (relativeCommutant (T i) (T (i + 1))) : ℝ) ≤
      (VonNeumannAlgebra.jonesIndex N M).toReal := by
  simpa only [pow_one] using (h.relativeCommutant_bound i 1).2

example (h : IsJonesTower N M T e tr) (i : ℕ) :
    Module.Finite ℂ (relativeCommutant (T i) (T (i + 2))) :=
  (h.relativeCommutant_bound i 2).1

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:12:26 +08:00
-/
import CatLib.Modular.WZW.TypeE8Upward
import CatLib.Modular.WZW.TypeE8DiagonalLower

open CatLib.WZW DynkinType TypeE8 CatLib.QuantumGroup.Lusztig
open CategoryTheory MonoidalCategory

example {k : ℕ} (hk : 2 ≤ k) (a : Weight .E₈ k) (x : Weight .E₈ (k+1))
    (h : x.degree = a.degree + eps 9) :
    ∃ w, GradedHighest x.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w :=
  nine_occurs hk a x h

#print axioms CatLib.WZW.Weight.highest_translate
#print axioms CatLib.WZW.Weight.diagonal_translate
#print axioms CatLib.WZW.TypeE8.nine_occurs
#print axioms CatLib.WZW.TypeE8.upward_occurs
#print axioms CatLib.WZW.TypeE8.diagonal_lower

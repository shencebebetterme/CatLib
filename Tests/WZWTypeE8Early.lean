/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:00:18 +08:00
-/
import CatLib.Modular.WZW.TypeE8Early

open CatLib.WZW DynkinType TypeE8 CatLib.QuantumGroup.Lusztig
open CategoryTheory MonoidalCategory

example {k : ℕ} (hk : 2 ≤ k) (a x : Weight .E₈ k)
    (h : x.degree = a.degree + eps 9) (hi : 9 ∈ newIndices a) :
    ∃ w, GradedHighest x.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w :=
  early_occurs hk a x 9 h hi (Or.inr rfl)

#print axioms CatLib.WZW.TypeE8.early_occurs

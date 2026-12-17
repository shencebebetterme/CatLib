/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:08:20 +08:00
-/
import CatLib.Modular.WZW.TypeE8Occurrence

/-! # Occurrence of the folded label in an E₈ adjoint row -/

open CatLib CatLib.WZW DynkinType TypeE8 CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ} {hk : 2 ≤ k} {a : Weight E₈ k} (r : Row hk a)

example (x : Weight E₈ k) (ne : x ≠ a)
    (h : Nonempty (Retract x.integrableModule
      (a.integrableModule ⊗ (adjoint hk).integrableModule))) :
    ∃ i, r.label i = closedLabel x ∧ ¬ r.Outer i := by
  obtain ⟨i,hi⟩ := r.label_of_retract x h
  refine ⟨i,hi,fun h' => ne ?_⟩
  exact Subtype.ext (congrArg (fun q : Weight E₈ (k+1) => q.val) (hi.symm.trans (r.outer_label i h')))

#print axioms TypeE8.Row.not_regular
#print axioms TypeE8.Row.label_of_component
#print axioms TypeE8.Row.label_of_highest
#print axioms TypeE8.Row.label_of_retract

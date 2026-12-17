/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:59:48 +08:00
-/
import CatLib.Modular.WZW.TypeE8Parents
import CatLib.Modular.WZW.TypeE8TwistShift

open CatLib.WZW DynkinType TypeE8

example {k : ℕ} (a : Weight .E₈ k) (i : Fin 120) (c : Weight .E₈ (k+1))
    (h : c.degree = a.degree + eps i) :
    closedTwist k c = a.twist * v k ^ (position a.val i + 1) :=
  twist_shift k a c i h

example : stepLevel 0 = 2 ∧ stepLevel 9 = 1 ∧ stepLevel 23 = 0 := by decide

example {k : ℕ} (a : Weight .E₈ k) (i : Fin 120) (c : Weight .E₈ (k+1))
    (h : c.degree = a.degree + eps i) (hc : E₈.level a.val < E₈.level c.val)
    (hi : i ∉ newIndices a) :
    ∃ (b : Weight .E₈ k) (j : Fin 120), size b < size a ∧ c.degree = b.degree + eps j ∧ j.val ≤ 7 := by
  obtain ⟨b,j,_,hl,e,_,hj⟩ := earlier_parent a c i h hc hi
  exact ⟨b,j,hl,e,hj⟩

#print axioms CatLib.WZW.TypeE8.step_injective
#print axioms CatLib.WZW.TypeE8.step_level_le_one
#print axioms CatLib.WZW.TypeE8.adjoint_induction
#print axioms CatLib.WZW.TypeE8.earlier_parent
#print axioms CatLib.WZW.TypeE8.twist_shift

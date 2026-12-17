/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:19:51 +08:00
-/
import CatLib.Modular.WZW.TypeFTwistShift
import CatLib.Modular.WZW.TypeFSpecial
import CatLib.Modular.WZW.TypeFResidual

open CatLib.WZW CatLib.WZW.TypeF CatLib.WZW.DynkinType

example : newIndices (vector (k := 1) le_rfl) = {0,1,7} := by decide

example : critical (⟨![1,0,0,1],by decide⟩ : Weight .F₄ 3) := by
  exact ⟨rfl,rfl,rfl⟩

example : special (⟨![0,1,0,0],by decide⟩ : Weight .F₄ 3) := by
  exact ⟨rfl,rfl,rfl⟩

example : Weight.degree (⟨![1,0,0,1],by decide⟩ : Weight .F₄ 3) + eps 1 =
    Weight.degree (⟨![0,1,0,0],by decide⟩ : Weight .F₄ 3) + eps 3 := by decide +kernel

example : VectorSquare.det (v 1) (v 1 ^ 6) (VectorSquare.value (v 1) VectorSquare.row₇) ≠ 0 :=
  VectorSquare.det_seven le_rfl

example (k : ℕ) (a : Weight .F₄ k) (x : Weight .F₄ (k+1)) (i : Fin 12)
    (h : x.degree = a.degree + eps i) : closedTwist k x ≠ a.twist := by
  rw [twist_shift k a x i h]
  exact fun e => twist_ne_one k a i
    (mul_left_cancel₀ a.twist_ne_zero (e.trans (mul_one _).symm))

#print axioms TypeF.twist_shift
#print axioms TypeF.earlier_parent
#print axioms TypeF.critical_parent
#print axioms TypeF.special_bound
#print axioms TypeF.residual_zero

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:03:11 +08:00
-/
import CatLib.Modular.WZW.TypeGFusion
import CatLib.Modular.WZW.TypeGReverse

/-! # Weight basis, character and vector fusion in type G₂ -/

open CatLib CatLib.WZW DynkinType TypeG CategoryTheory MonoidalCategory
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk

example : Module.finrank ℂ (V).alcoveModule.obj.V = 7 := by
  let := (V).alcoveFintype
  rw [Module.finrank_eq_card_basis (V).alcoveModule.p.basis, ← Fintype.card_congr (vectorEquiv hk)]
  simp

example (b : Fin 2 → ℕ) :
    G₂.probeValue k (V).integrableModule b = 1 + ∑ j, y k b j := vector_probe hk b

example : (V).HasAlcoveCharacter := vector_character hk

example : G₂.verlinde k (V) (V) (V) = 1 := by
  rw [vector_verlinde_self]
  exact ite_eq_left (by decide : (1 : ℕ) ≠ 0)

example : G₂.verlinde k (V) (V) (Weight.vacuum _ _) = 1 := by
  have h : Weight.vacuum G₂ k ≠ vector hk := by
    intro h
    have e := congrFun (congrArg Subtype.val h) 1
    exact Nat.zero_ne_one e
  rw [vector_verlinde hk _ _ h]
  refine ite_eq_left ⟨(false,0),?_⟩
  rw [vector_degree]
  change _ = eps 0 + -eps 0
  rw [add_neg_cancel]
  ext i
  simp [Weight.degree,Weight.vacuum]

#print axioms TypeG.seven_subquotient
#print axioms TypeG.vectorEquiv
#print axioms TypeG.vector_probe
#print axioms TypeG.vector_character
#print axioms TypeG.vector_verlinde_all
#print axioms TypeG.reverse_vector

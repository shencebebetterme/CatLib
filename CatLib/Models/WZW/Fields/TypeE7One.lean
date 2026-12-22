/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:26:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE7Two

/-! # The two character columns at E₇ level one -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "O" => Weight.vacuum E₇ 1
local notation "D" => vector (k := 1) le_rfl
local notation "L" => Weight E₇ 1

private theorem labels (a : L) : a = (O) ∨ a = (D) := by
  have le := a.property
  rw [level_eq] at le
  by_cases e : a.val 6 = 0
  · left
    apply Subtype.ext
    funext i
    change a.val i = 0
    change Fin 7 at i
    fin_cases i <;> simp <;> omega
  right
  apply Subtype.ext
  funext i
  change a.val i = (Pi.single 6 1 : Fin 7 → ℕ) i
  change Fin 7 at i
  fin_cases i <;> simp <;> omega

theorem level_one [Fintype (SimpleClass (W .E₇ 1))] :
    (fusionBasedRingData (C := W .E₇ 1) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W .E₇ 1) ℂ).simpleFPField = ⊥ ∧
    eigenvalueField E₇ 1 = ⊥ := by
  obtain ⟨g,s⟩ := generates (k := 1) le_rfl
  rw [g,s,vector_one,Complex.ofReal_one,one_pow]
  have o : ℚ⟮(1:ℂ)⟯ = ⊥ := bot_unique (adjoin_simple_le_iff.mpr (one_mem _))
  refine ⟨o,o,bot_unique ((eigenvalueField_le_iff _).mpr ?_)⟩
  intro a b
  rcases labels a with rfl|rfl
  · rw [character_vacuum,Pi.one_apply]; exact one_mem _
  have u : (univ : Finset (L)) = {(O),(D)} := by ext i; simp [labels i]
  have h := congrFun (E₇.verlinde_mul 1 (D) (D)) b
  rw [u,sum_insert (by decide +kernel),sum_singleton] at h
  have v : E₇.verlinde 1 (D) (D) (O) = 1 := by
    rw [vector_verlinde,ite_eq_left ⟨(false,0),by decide +kernel⟩]
  have w : E₇.verlinde 1 (D) (D) (D) = 0 := by
    rw [vector_verlinde,ite_eq_right (by decide +kernel)]
  simp only [v,w,one_smul,zero_smul,add_zero,characterBasis_apply,character_vacuum,
    Pi.one_apply,Pi.mul_apply,← sq] at h
  rcases sq_eq_one_iff.mp h.symm with e|e <;> rw [e] <;> norm_num

end CatLib.WZW.TypeE7

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:36:00 +08:00
-/
module

public import CatLib.Models.WZW.Fields.ExceptionalDegree
public import CatLib.Models.WZW.Fields.TypeADimension
public import CatLib.Models.WZW.Fields.TypeBLevels
public import CatLib.Models.WZW.Fields.TypeCLow
public import CatLib.Models.WZW.Fields.TypeDLevels
public import CatLib.Models.WZW.Fields.TypeE6Fields
public import CatLib.Models.WZW.Fields.TypeE7One

/-! # A uniform table for the global FP dimension field in every type -/

@[expose] public section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Real
open SlTwo (realField)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

inductive GlobalEntry
  | rational
  | real (m : ℕ) (hm : 2 < m)
  | sqrtSix
  | sqrtTwentyOne
  | fFour
  | eFive

noncomputable def GlobalEntry.field : GlobalEntry → IntermediateField ℚ ℂ
  | .rational => ⊥
  | .real m _ => realField m
  | .sqrtSix => ℚ⟮(√6 : ℂ)⟯
  | .sqrtTwentyOne => ℚ⟮(√21 : ℂ)⟯
  | .fFour => ℚ⟮TypeF.generator⟯
  | .eFive => ℚ⟮TypeE8.generator⟯

def GlobalEntry.small : GlobalEntry → Option ℕ
  | .rational => some 1
  | .real m _ => smallDegree m
  | .sqrtSix | .sqrtTwentyOne => some 2
  | .fFour => some 3
  | .eFive => some 6

theorem GlobalEntry.small_eq (e : GlobalEntry) : e.small =
    if Module.finrank ℚ e.field ≤ 9 then some (Module.finrank ℚ e.field) else none := by
  cases e
  · simp [small,field,IntermediateField.finrank_bot]
  · rename_i m hm; exact smallDegree_eq hm
  · have h := sqrt_degree (by norm_num : ¬ IsSquare 6)
    rw [show (((6:ℕ):ℝ)) = 6 by norm_num] at h
    simp [small,field,h]
  · have h := sqrt_degree (by norm_num : ¬ IsSquare 21)
    rw [show (((21:ℕ):ℝ)) = 21 by norm_num] at h
    simp [small,field,h]
  · simp [small,field,TypeF.degree_four]
  · simp [small,field,TypeE8.degree_five]

variable (t : DynkinType) {k : ℕ} (hk : 1 ≤ k)

def globalEntry : GlobalEntry :=
  let m := t.shiftedLevel k
  have b : 2 < m := by
    have := t.one_lt_dualCoxeter
    change 2 < k + t.dualCoxeter
    omega
  match t with
  | .A _ _ => if k = 1 then .rational else .real m b
  | .B _ _ => if k ≤ 2 then .rational else .real (2*m) (by omega)
  | .C n hn => if k = 1 then .real (n+2) (by omega) else
      if n = 2 ∧ k = 2 then .rational else .real (2*m) (by omega)
  | .D _ _ => if k ≤ 2 then .rational else .real m b
  | .E₆ => if k = 1 then .rational else if k = 3 then .real 10 (by decide) else .real m b
  | .E₇ => if k = 1 then .rational else if k = 2 then .real 10 (by decide) else
      if k = 3 then .sqrtTwentyOne else .real m b
  | .E₈ => if k ≤ 2 then .rational else if k = 3 then .real 11 (by decide) else
      if k = 5 then .eFive else .real m b
  | .F₄ => if k = 1 then .real 5 (by decide) else if k = 3 then .sqrtSix else
      if k = 4 then .fFour else .real (2*m) (by omega)
  | .G₂ => if k = 1 then .real 10 (by decide) else if k = 3 then .sqrtTwentyOne else
      if k = 4 then .sqrtSix else .real (3*m) (by omega)

variable [Fintype (SimpleClass (W t k))]
local notation "BData" => fusionBasedRingData (C := W t k) ℂ

theorem global_table : (BData).globalFPField = (globalEntry t hk).field := by
  cases t with
  | A n hn =>
    rw [(TypeA.dimension_fields hn hk).1]
    by_cases e : k = 1 <;> simp [globalEntry,e,GlobalEntry.field]
  | B n hn =>
    by_cases h : k ≤ 2
    · rcases (by omega : k = 1 ∨ k = 2) with rfl|rfl
      · exact (TypeB.level_one hn).1
      exact (TypeB.level_two hn).1
    simpa only [globalEntry,ite_eq_right h,GlobalEntry.field] using TypeB.global_field hn (by omega : 3 ≤ k)
  | C n hn =>
    by_cases e : k = 1
    · subst k; exact TypeC.level_one hn
    by_cases h : n = 2 ∧ k = 2
    · obtain ⟨rfl,rfl⟩ := h; exact TypeC.two_two.1
    simpa only [globalEntry,ite_eq_right e,ite_eq_right h,GlobalEntry.field] using
      TypeC.global_field hn (by omega : 2 ≤ k) (by omega)
  | D n hn =>
    by_cases h : k ≤ 2
    · rcases (by omega : k = 1 ∨ k = 2) with rfl|rfl
      · exact (TypeD.level_one hn).1
      exact (TypeD.level_two hn).1
    simpa only [globalEntry,ite_eq_right h,GlobalEntry.field] using TypeD.global_field hn (by omega : 3 ≤ k)
  | E₆ =>
    by_cases h : 4 ≤ k
    · simpa only [globalEntry,ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 3 by omega),
        GlobalEntry.field] using TypeE6.global_field h
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl|rfl|rfl
    · exact TypeE6.level_one.1
    · exact TypeE6.level_two.1
    exact TypeE6.level_three.1.trans TypeE6.ten.symm
  | E₇ =>
    by_cases h : 4 ≤ k
    · simpa only [globalEntry,ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 2 by omega),
        ite_eq_right (show k ≠ 3 by omega),GlobalEntry.field] using TypeE7.global_field h
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl|rfl|rfl
    · exact TypeE7.level_one.1
    · exact TypeE7.level_two.1.trans TypeE6.ten.symm
    exact TypeE7.level_three.1
  | E₈ =>
    by_cases h : 4 ≤ k ∧ k ≠ 5
    · simpa only [globalEntry,ite_eq_right (show ¬k ≤ 2 by omega),ite_eq_right (show k ≠ 3 by omega),
        ite_eq_right h.2,GlobalEntry.field] using (TypeE8.fields h.1 h.2).1
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5) with rfl|rfl|rfl|rfl
    · exact TypeE8.level_one.1
    · exact TypeE8.level_two.1
    · exact TypeE8.level_three.1
    exact TypeE8.level_five.1
  | F₄ =>
    by_cases h : k = 2 ∨ 5 ≤ k
    · simpa only [globalEntry,ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 3 by omega),
        ite_eq_right (show k ≠ 4 by omega),GlobalEntry.field] using (TypeF.generic h).1
    rcases (by omega : k = 1 ∨ k = 3 ∨ k = 4) with rfl|rfl|rfl
    · exact TypeF.level_one.1
    · exact TypeF.level_three.1
    exact TypeF.level_four.1
  | G₂ =>
    by_cases h : k = 2 ∨ 5 ≤ k
    · simpa only [globalEntry,ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 3 by omega),
        ite_eq_right (show k ≠ 4 by omega),GlobalEntry.field] using (TypeG.generic h).1
    rcases (by omega : k = 1 ∨ k = 3 ∨ k = 4) with rfl|rfl|rfl
    · exact TypeG.level_one.1.trans TypeE6.ten.symm
    · exact TypeG.level_three.1
    exact TypeG.level_four.1

theorem small_table : (globalEntry t hk).small =
    if Module.finrank ℚ (BData).globalFPField ≤ 9 then
      some (Module.finrank ℚ (BData).globalFPField) else none := by
  rw [global_table t hk,GlobalEntry.small_eq]

end CatLib.WZW

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:00:25 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Dimension

/-! # E₈ at levels one and two, including the global field correction at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Real

theorem level_one [Fintype (SimpleClass (W .E₈ 1))] :
    (fusionBasedRingData (C := W .E₈ 1) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W .E₈ 1) ℂ).simpleFPField = ⊥ ∧
    eigenvalueField E₈ 1 = ⊥ := by
  have h : eigenvalueField E₈ 1 ≤ ⊥ := by
    apply (eigenvalueField_le_iff _).mpr
    intro a b
    rw [eq_vacuum_of_lt_two (by decide) a,character_vacuum,Pi.one_apply]
    exact one_mem _
  have p := (field_bounds (t := E₈) (k := 1)).2.2.trans h
  exact ⟨bot_unique ((fusionBasedRingData (C := W .E₈ 1) ℂ).globalFPField_le.trans p),bot_unique p,bot_unique h⟩

local notation "D" => adjoint (k := 2) le_rfl
local notation "O" => Weight.vacuum E₈ 2
local notation "L" => Weight E₈ 2

def other : L := ⟨Pi.single 0 1,by decide⟩

private theorem labels (a : L) : a = (O) ∨ a = (D) ∨ a = other := by
  rcases level_two_labels a with e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  exact Or.inr (Or.inr (Subtype.ext e))

local notation "χ" => E₈.character 2

private theorem product (a b : L) :
    E₈.verlinde 2 (D) a (O) + E₈.verlinde 2 (D) a (D) * χ (D).val b +
      E₈.verlinde 2 (D) a other * χ other.val b = χ (D).val b * χ a.val b := by
  have eq : (univ : Finset (L)) = {(O),(D),other} := by ext i; simp [labels i]
  have h := congrFun (E₈.verlinde_mul 2 (D) a) b
  rw [eq,sum_insert (by decide),sum_insert (by decide),sum_singleton] at h
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,characterBasis_apply,
    character_vacuum,Pi.one_apply,mul_one,add_assoc] using h

theorem eigenvalues (b : L) :
    1 + χ other.val b = χ (D).val b ^ 2 ∧ χ (D).val b = χ (D).val b * χ other.val b := by
  have a := product (D) b
  have c := product other b
  have d : ∀ x : L, (x = (D) ∨ x = other) → E₈.verlinde 2 (D) x x = 0 := by
    intro x hx
    rw [adjoint_verlinde_self]
    have h : E₈.level x.val = 2 ∧ (univ.filter fun i => x.val i ≠ 0).card = 1 := by
      rcases hx with rfl|rfl <;> decide +kernel
    rw [h.1,h.2]; norm_num
  rw [d _ (Or.inl rfl),adjoint_verlinde _ _ _ (by decide),
    adjoint_verlinde _ _ _ (by decide)] at a
  rw [d _ (Or.inr rfl),adjoint_verlinde _ _ _ (by decide),
    adjoint_verlinde _ _ _ (by decide)] at c
  norm_num [show ∃ j, (O).degree = (D).degree + step j from ⟨(false,0),by decide +kernel⟩,
    show ∃ j, other.degree = (D).degree + step j from ⟨(true,23),by decide +kernel⟩,sq] at a
  norm_num [show ¬∃ j, (O).degree = other.degree + step j by decide +kernel,
    show ∃ j, (D).degree = other.degree + step j from ⟨(false,23),by decide +kernel⟩] at c
  rw [sq]
  exact ⟨a,c⟩

theorem adjoint_two : (D).qdim = √2 := by
  obtain ⟨a,b⟩ := eigenvalues (O)
  simp only [character_qdim] at a b
  have h := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (D).qdim_pos.ne')
    ((mul_one _).trans b)
  rw [← h,one_add_one_eq_two] at a
  have sq : (D).qdim^2 = 2 := by exact_mod_cast a.symm
  rw [← sq,Real.sqrt_sq (D).qdim_pos.le]

theorem level_two [Fintype (SimpleClass (W .E₈ 2))] :
    (fusionBasedRingData (C := W .E₈ 2) ℂ).globalFPField = ⊥ ∧
    (fusionBasedRingData (C := W .E₈ 2) ℂ).simpleFPField = ℚ⟮(√2 : ℂ)⟯ ∧
    eigenvalueField E₈ 2 = ℚ⟮(√2 : ℂ)⟯ ∧ ℚ⟮(√2 : ℂ)⟯ ≠ ⊥ := by
  have s := generates (k := 2) le_rfl
  rw [adjoint_two] at s
  have m := mem_adjoin_simple_self ℚ (√2 : ℂ)
  have p : (√2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨bot_unique (adjoint_bounds le_rfl (k := 2) (show Bounds ⊥ ℚ⟮(√2 : ℂ)⟯ (D) from ?_)).1,s,
    le_antisymm ((eigenvalueField_le_iff _).mpr ?_) (s.symm.le.trans field_bounds.2.2),?_⟩
  · rw [Bounds,adjoint_two,p]; exact ⟨by norm_num,m⟩
  · intro a b
    obtain ⟨h,g⟩ := eigenvalues b
    have t : χ (D).val b ∈ ℚ⟮(√2 : ℂ)⟯ := by
      by_cases z : χ (D).val b = 0
      · rw [z]; exact zero_mem _
      rw [← mul_left_cancel₀ z ((mul_one _).trans g),one_add_one_eq_two,← p] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with e|e
      · rwa [e]
      rw [e]; exact neg_mem m
    rcases labels a with rfl|rfl|rfl
    · rw [character_vacuum,Pi.one_apply]; exact one_mem _
    · exact t
    rw [show χ other.val b = χ (D).val b ^ 2 - 1 by linear_combination h]
    exact sub_mem (pow_mem t 2) (one_mem _)
  · intro h
    rw [h] at m
    obtain ⟨q,hq⟩ := mem_bot.mp m
    exact irrational_sqrt_two ⟨q,by exact_mod_cast (show (q : ℂ) = _ from hq)⟩

end CatLib.WZW.TypeE8

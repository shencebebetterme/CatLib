/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:02:34 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGShift
public import CatLib.Modular.WZW.CharacterEvaluation

/-! # Weyl character and fusion of the seven-dimensional G₂ module

Each admissible signed step has coefficient one. The single zero
letter contributes to the diagonal precisely when the short coordinate
is positive. At the vacuum the only surviving step gives the vector
label, hence also its formal Weyl character.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType Finset Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => G₂
local notation "J" => Bool × Fin 3
local notation "U" => (2 : Fin 3)
local notation "S" => (1 : Fin 2)
local notation "L" => Weight (T) k
local notation "Z" => Equiv.symm (dynkinCoordinates (T))
local notation "V" => vector hk
local notation "C" => characterBasis (T) k
local notation "O" => Weight.vacuum (T) k

theorem vector_translations (a : L) :
    (V).actualCharacter * (C) a = (C) a +
      ∑ j : J, (T).shiftedRow k ((Z) (step j) + a.shifted) := by
  let := (V).alcoveFintype
  rw [(V).actualCharacter_mul_basis]
  trans ∑ j : Option (J), (T).shiftedRow k ((Z) (vectorLetter j) + a.shifted)
  · symm
    refine Fintype.sum_equiv (vectorEquiv hk) _ _ (fun j => ?_)
    rw [degree_vectorEquiv hk j]
  have e := (T).lattice_add 0 0
  rw [add_zero,left_eq_add] at e
  rw [Fintype.sum_option,vectorLetter,e,zero_add,shiftedRow_shifted]
  rfl

private theorem sum_steps (a c : L) :
    (∑ j : J, if c.degree = a.degree + step j then (1 : ℂ) else 0) =
      if ∃ j : J, c.degree = a.degree + step j then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact ite_eq_left hj
    intro i _ hi
    exact ite_eq_right fun he => hi (step_injective (add_left_cancel (he.symm.trans hj)))
  · rename_i h
    exact sum_eq_zero fun i _ => ite_eq_right fun he => h ⟨i,he⟩

theorem vector_coeff (a c : L) :
    (C).repr ((V).actualCharacter * (C) a) c =
      (if ∃ j : J, c.degree = a.degree + step j then 1 else 0) +
        if c = a ∧ a.val (S) ≠ 0 then 1 else 0 := by
  rw [vector_translations,map_add,Finsupp.add_apply,Basis.repr_self,Finsupp.single_apply,
    map_sum,Finsupp.finsetSum_apply]
  rw [sum_congr (rfl : (univ : Finset (J)) = univ) (fun j _ => step_repr j a c)]
  rw [sum_sub_distrib,sum_steps]
  rw [sum_eq_single_of_mem (false,U) (mem_univ _)
    (fun i _ hi => ite_eq_right (fun h => hi h.1))]
  by_cases e : c = a
  · subst c
    by_cases h : a.val (S) = 0 <;> simp [h]
    ring
  simp [e,Ne.symm e]

theorem vacuum_step (c : L) :
    (∃ j : J, c.degree = (O).degree + step j) ↔ c = (V) := by
  have hz : (O).degree = 0 := by ext i; simp [Weight.degree,Weight.vacuum]
  simp_rw [hz,zero_add]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨w,hw⟩ := vector_mem hk j
    have h : c.vector = (V).vector := by
      apply (T).dominant_unique _ _ w
      · change w.val (V).vector = ((Z) c.degree).val
        rw [hj]
        exact congrArg Subtype.val hw
      · simp [Weight.vector]
      simp [Weight.vector]
    exact Weight.degree_injective ((T).dynkinCoordinates.symm.injective h)
  · rintro rfl
    exact ⟨(true,0),vector_degree hk⟩

/-- The Weyl character identity holds for every positive level. -/
theorem vector_character : (V).HasAlcoveCharacter := by
  have eq : (V).actualCharacter = (C) (V) := by
    have he : (C) (O) = 1 := by rw [characterBasis_apply,character_vacuum]
    apply (C).repr.injective
    ext c
    have h := vector_coeff hk (O) c
    rw [he,mul_one] at h
    rw [h,Basis.repr_self,Finsupp.single_apply]
    simp only [vacuum_step hk c]
    have hz : (O).val (S) = 0 := rfl
    simp [hz,eq_comm]
  apply Weight.hasAlcoveCharacter_of_actualCharacter
  rw [eq,characterBasis_apply]
  exact fun _ => rfl

theorem vector_verlinde_all (a c : L) :
    (T).verlinde k (V) a c =
      (if ∃ j : J, c.degree = a.degree + step j then 1 else 0) +
        if c = a ∧ a.val (S) ≠ 0 then 1 else 0 := by
  have e : (V).actualCharacter = (C) (V) :=
    (funext fun b => (V).actualCharacter_eq b (vector_character hk)).trans
      ((T).characterBasis_apply k (V)).symm
  rw [verlinde, ← e,vector_coeff]

theorem vector_verlinde (a c : L) (hne : c ≠ a) :
    (T).verlinde k (V) a c = if ∃ j : J, c.degree = a.degree + step j then 1 else 0 := by
  rw [vector_verlinde_all,ite_eq_right (show ¬ (c = a ∧ a.val (S) ≠ 0) from fun h => hne h.1),add_zero]

theorem vector_verlinde_self (a : L) :
    (T).verlinde k (V) a a = if a.val (S) ≠ 0 then 1 else 0 := by
  have h : ¬ ∃ j : J, a.degree = a.degree + step j := by
    rintro ⟨j,hj⟩
    exact step_ne_zero j (left_eq_add.mp hj)
  rw [vector_verlinde_all,ite_eq_right h,zero_add]
  simp

end CatLib.WZW.TypeG

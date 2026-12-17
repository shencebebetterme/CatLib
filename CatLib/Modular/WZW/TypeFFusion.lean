/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:16:04 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFVector
public import CatLib.Modular.WZW.TypeFShift
public import CatLib.Modular.WZW.CharacterEvaluation

/-! # Weyl character and fusion of the short fundamental F₄ module

The two zero-weight vectors each give one copy of the initial character
row. Subtracting the two reflected short roots leaves one diagonal
coefficient for each positive short coordinate. All other coefficients
are the admissible short-root steps, each with multiplicity one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType Finset Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "J" => Bool × Fin 12
local notation "L" => Weight F₄ k
local notation "Z" => Equiv.symm (dynkinCoordinates F₄)
local notation "V" => vector hk
local notation "C" => characterBasis F₄ k
local notation "O" => Weight.vacuum F₄ k

theorem vector_translations (a : L) :
    (V).actualCharacter * (C) a = (C) a + (C) a +
      ∑ j : J, F₄.shiftedRow k ((Z) (step j) + a.shifted) := by
  rw [(V).actualCharacter_mul_basis]
  refine (vector_sum hk (fun d => F₄.shiftedRow k ((Z) d + a.shifted))).trans ?_
  have e := F₄.lattice_add 0 0
  rw [add_zero,left_eq_add] at e
  rw [e,zero_add,shiftedRow_shifted]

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

private theorem sum_correction (a c : L) (u : J) (i : Fin 4) :
    (∑ j : J, if j = u ∧ a.val i = 0 ∧ c = a then (1 : ℂ) else 0) =
      if a.val i = 0 ∧ c = a then 1 else 0 := by
  rw [sum_eq_single_of_mem u (mem_univ _) (fun j _ hj => ite_eq_right (fun h => hj h.1))]
  simp

theorem vector_coeff (a c : L) :
    (C).repr ((V).actualCharacter * (C) a) c =
      (if ∃ j : J, c.degree = a.degree + step j then 1 else 0) +
        (if c = a ∧ a.val 2 ≠ 0 then 1 else 0) +
        (if c = a ∧ a.val 3 ≠ 0 then 1 else 0) := by
  rw [vector_translations,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,
    Basis.repr_self,Finsupp.single_apply,map_sum,Finsupp.finsetSum_apply,
    sum_congr (rfl : (univ : Finset (J)) = univ) (fun j _ => step_repr j a c)]
  rw [sum_sub_distrib,sum_sub_distrib,sum_steps,sum_correction,sum_correction]
  by_cases e : c = a
  · subst c
    by_cases h : a.val 2 = 0 <;> by_cases g : a.val 3 = 0 <;> simp [h,g] <;> ring
  simp [e,Ne.symm e]

private theorem dominant_letter :
    ∀ j : J, (∀ i : Fin 4, 0 ≤ step j i) → j = (true,0) := by decide +kernel

theorem vacuum_step (c : L) :
    (∃ j : J, c.degree = (O).degree + step j) ↔ c = (V) := by
  have hz : (O).degree = 0 := by ext i; simp [Weight.degree,Weight.vacuum]
  simp_rw [hz,zero_add]
  constructor
  · rintro ⟨j,hj⟩
    have h := dominant_letter j (by rw [← hj]; exact fun i => Int.natCast_nonneg _)
    exact Weight.degree_injective (hj.trans ((congrArg step h).trans (vector_degree hk).symm))
  · rintro rfl
    exact ⟨(true,0),vector_degree hk⟩

/-- The formal Weyl character of the specialized short fundamental module. -/
theorem vector_character : (V).HasAlcoveCharacter := by
  have eq : (V).actualCharacter = (C) (V) := by
    have he : (C) (O) = 1 := by rw [characterBasis_apply,character_vacuum]
    apply (C).repr.injective
    ext c
    have h := vector_coeff hk (O) c
    rw [he,mul_one] at h
    rw [h,Basis.repr_self,Finsupp.single_apply]
    simp only [vacuum_step hk c]
    simp [show (O).val 2 = 0 from rfl,show (O).val 3 = 0 from rfl,eq_comm]
  apply Weight.hasAlcoveCharacter_of_actualCharacter
  rw [eq,characterBasis_apply]
  exact fun _ => rfl

theorem vector_verlinde_all (a c : L) :
    F₄.verlinde k (V) a c =
      (if ∃ j : J, c.degree = a.degree + step j then 1 else 0) +
        (if c = a ∧ a.val 2 ≠ 0 then 1 else 0) +
        (if c = a ∧ a.val 3 ≠ 0 then 1 else 0) := by
  have e : (V).actualCharacter = (C) (V) :=
    (funext fun b => (V).actualCharacter_eq b (vector_character hk)).trans
      (F₄.characterBasis_apply k (V)).symm
  rw [verlinde,← e,vector_coeff]

theorem vector_verlinde (a c : L) (hne : c ≠ a) :
    F₄.verlinde k (V) a c = if ∃ j : J, c.degree = a.degree + step j then 1 else 0 := by
  rw [vector_verlinde_all]
  simp [hne]

theorem vector_verlinde_self (a : L) :
    F₄.verlinde k (V) a a =
      (if a.val 2 ≠ 0 then 1 else 0) + (if a.val 3 ≠ 0 then 1 else 0) := by
  have h : ¬ ∃ j : J, a.degree = a.degree + step j := by
    rintro ⟨j,hj⟩
    exact step_ne_zero j (left_eq_add.mp hj)
  rw [vector_verlinde_all,ite_eq_right h,zero_add]
  simp

end CatLib.WZW.TypeF

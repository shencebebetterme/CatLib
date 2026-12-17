/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:02:55 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Vector
public import CatLib.Modular.WZW.TypeE8Shift
public import CatLib.Modular.WZW.CharacterEvaluation

/-! # Weyl character and adjoint fusion for E₈

Each nonzero coordinate contributes one ordinary diagonal term.
On the top level the highest-root reflection removes one copy.
All other nonzero coefficients are the admissible root shifts,
each with multiplicity one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType Finset Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {k : ℕ} (hk : 2 ≤ k)
local notation "J" => Bool × Fin 120
local notation "L" => Weight E₈ k
local notation "Z" => Equiv.symm (dynkinCoordinates E₈)
local notation "V" => adjoint hk
local notation "C" => characterBasis E₈ k
local notation "O" => Weight.vacuum E₈ k

theorem adjoint_translations (a : L) :
    (V).actualCharacter * (C) a = (8 : ℕ) • (C) a +
      ∑ j : J, E₈.shiftedRow k ((Z) (step j) + a.shifted) := by
  rw [(V).actualCharacter_mul_basis]
  refine (adjoint_sum hk (fun d => E₈.shiftedRow k ((Z) d + a.shifted))).trans ?_
  have e := E₈.lattice_add 0 0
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

private theorem correction (x : J) (P : Prop) [Decidable P] :
    (∑ j : J, if j = x ∧ P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  rw [sum_eq_single_of_mem x (mem_univ _) (fun j _ hj => ite_eq_right (fun h => hj h.1))]
  simp

theorem adjoint_coeff (a c : L) :
    (C).repr ((V).actualCharacter * (C) a) c =
      (if ∃ j : J, c.degree = a.degree + step j then 1 else 0) +
        (if c = a then ((univ.filter fun i => a.val i ≠ 0).card : ℂ) -
          (if E₈.level a.val = k then 1 else 0) else 0) := by
  rw [adjoint_translations,map_add,map_nsmul,Finsupp.add_apply,Finsupp.smul_apply,
    Basis.repr_self,Finsupp.single_apply,map_sum,Finsupp.finsetSum_apply,
    sum_congr (rfl : (univ : Finset (J)) = univ) (fun j _ => step_repr j a c)]
  rw [sum_sub_distrib,sum_sub_distrib,sum_steps,correction]
  have e : (∑ j : J, ∑ i, if j = negativeSimple i ∧ a.val i = 0 ∧ c = a then (1:ℂ) else 0) =
      ∑ i, if a.val i = 0 ∧ c = a then 1 else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => correction _ _
  rw [e]
  by_cases h : c = a
  · subst c
    have hs : (∑ i, if a.val i = 0 then (1:ℂ) else 0) +
        (↑((univ.filter fun i => a.val i ≠ 0).card) : ℂ) = 8 := by
      rw [← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      rw [← Nat.cast_add,Finset.card_filter_add_card_filter_not]
      simp [rank]
    simp only [and_true,ite_true,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
    linear_combination -hs
  simp [h,Ne.symm h]

private theorem dominant_letter :
    ∀ j : J, (∀ i : Fin 8, 0 ≤ step j i) → j = (true,0) := by decide +kernel

theorem vacuum_step (c : L) :
    (∃ j : J, c.degree = (O).degree + step j) ↔ c = (V) := by
  have hz : (O).degree = 0 := by ext i; simp [Weight.degree,Weight.vacuum]
  simp_rw [hz,zero_add]
  constructor
  · rintro ⟨j,hj⟩
    have h := dominant_letter j (by rw [← hj]; exact fun i => Int.natCast_nonneg _)
    exact Weight.degree_injective (hj.trans ((congrArg step h).trans (adjoint_degree hk).symm))
  · rintro rfl
    exact ⟨(true,0),adjoint_degree hk⟩

/-- The formal Weyl character of the specialized adjoint module. -/
theorem adjoint_character : (V).HasAlcoveCharacter := by
  have eq : (V).actualCharacter = (C) (V) := by
    have he : (C) (O) = 1 := by rw [characterBasis_apply,character_vacuum]
    apply (C).repr.injective
    ext c
    have h := adjoint_coeff hk (O) c
    rw [he,mul_one] at h
    rw [h,Basis.repr_self,Finsupp.single_apply]
    simp only [vacuum_step hk c]
    simp [show (O).val = 0 from rfl,eq_comm,show E₈.level 0 = 0 by simp [level],show k ≠ 0 by omega]
  apply Weight.hasAlcoveCharacter_of_actualCharacter
  rw [eq,characterBasis_apply]
  exact fun _ => rfl

theorem adjoint_verlinde_all (a c : L) :
    E₈.verlinde k (V) a c =
      (if ∃ j : J, c.degree = a.degree + step j then 1 else 0) +
        (if c = a then ((univ.filter fun i => a.val i ≠ 0).card : ℂ) -
          (if E₈.level a.val = k then 1 else 0) else 0) := by
  have e : (V).actualCharacter = (C) (V) :=
    (funext fun b => (V).actualCharacter_eq b (adjoint_character hk)).trans
      (E₈.characterBasis_apply k (V)).symm
  rw [verlinde,← e,adjoint_coeff]

theorem adjoint_verlinde (a c : L) (hne : c ≠ a) :
    E₈.verlinde k (V) a c = if ∃ j : J, c.degree = a.degree + step j then 1 else 0 := by
  rw [adjoint_verlinde_all]
  simp [hne]

theorem adjoint_verlinde_self (a : L) :
    E₈.verlinde k (V) a a =
      ((univ.filter fun i => a.val i ≠ 0).card : ℂ) - (if E₈.level a.val = k then 1 else 0) := by
  have h : ¬ ∃ j : J, a.degree = a.degree + step j := by
    rintro ⟨j,hj⟩
    exact step_ne_zero j (left_eq_add.mp hj)
  rw [adjoint_verlinde_all,ite_eq_right h,zero_add]
  simp

end CatLib.WZW.TypeE8

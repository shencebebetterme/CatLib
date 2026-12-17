/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:02:14 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGVector
public import CatLib.Modular.WZW.CharacterShift

/-! # The shifted signed vector letters in type G₂

The only step that can leave the closed chamber is subtraction of
the short simple root when the spin coordinate is zero. It reflects
back to the starting point and contributes with a minus sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType QuantumGroup.Lusztig WeightModule.Weyl Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : ℕ}
local notation "T" => G₂
local notation "J" => Bool × Fin 3
local notation "U" => (2 : Fin 3)
local notation "S" => (1 : Fin 2)
local notation "L" => Weight (T) k
local notation "Z" => Equiv.symm (dynkinCoordinates (T))

theorem step_level_le (j : J) : G₂.signedLevel (step j) ≤ 1 := by
  rcases j with ⟨_ | _,j⟩ <;> fin_cases j <;>
    norm_num [signedLevel,rank,Fin.sum_univ_two,step,eps,comark]

theorem step_shift_eq (j : J) (a c : L) :
    (Z) (step j) + a.shifted = c.shifted ↔ c.degree = a.degree + step j := by
  rw [Weight.shifted_eq,Weight.shifted_eq,← add_assoc,add_left_inj,add_comm]
  change (Z) a.degree + (Z) (step j) = (Z) c.degree ↔ _
  rw [← lattice_add,Equiv.apply_eq_iff_eq,eq_comm]

private theorem nonnegative_shift (j : J) (a : L)
    (h : ¬ (j = (false,U) ∧ a.val (S) = 0)) (i : Fin 2) :
    0 ≤ G₂.dynkinCoordinates ((Z) (step j) + a.shifted) i := by
  rw [coordinates_add,Pi.add_apply, Equiv.apply_symm_apply,Weight.coordinates_shifted]
  rcases j with ⟨_ | _,j⟩ <;> fin_cases j <;> fin_cases i <;>
    norm_num [step,eps] at h ⊢ <;> omega

theorem short_shift (a : L) (h : a.val (S) = 0) :
    (Z) (step (false,U)) + a.shifted =
      (T).onLattice ((T).weylEquiv ((T).wordEval [S])) a.shifted := by
  apply (T).dynkinCoordinates.injective
  rw [coordinates_add, Equiv.apply_symm_apply,(T).onLattice_word 0,degree_cons,degree_nil]
  change -eps (U) + (T).dynkinCoordinates a.shifted =
    (T).dynkinCoordinates a.shifted - (T).dynkinCoordinates a.shifted (S) • (T).cartan (S)
  rw [a.coordinates_shifted,h,Nat.cast_zero,zero_add,one_smul,short_degree,sub_eq_add_neg,add_comm]

theorem step_repr (j : J) (a c : L) :
    ((T).characterBasis k).repr ((T).shiftedRow k ((Z) (step j) + a.shifted)) c =
      (if c.degree = a.degree + step j then 1 else 0) -
        (if j = (false,U) ∧ a.val (S) = 0 ∧ c = a then 1 else 0) := by
  by_cases he : j = (false,U) ∧ a.val (S) = 0
  · obtain ⟨rfl,h⟩ := he
    have ne : c.degree ≠ a.degree + step (false,U) := by
      intro eq
      have e := congrFun eq (S)
      change (c.val (S) : ℤ) = (a.val (S) : ℤ) + -(eps (U) (S)) at e
      have hd : eps (U) (S) = 2 := by rw [short_degree,cartan_diag]
      rw [hd,h] at e
      omega
    rw [ite_eq_right ne,short_shift a h,shiftedRow_reflect,shiftedRow_shifted,
      map_neg,Finsupp.neg_apply,Basis.repr_self,Finsupp.single_apply]
    simp [h,eq_comm]
  rw [(T).shiftedRow_repr k _ (nonnegative_shift j a he)
    ((T).shiftedRow_bound k a _ (step_level_le j)),ite_eq_right
      (show ¬ (j = (false,U) ∧ a.val (S) = 0 ∧ c = a) from fun h => he ⟨h.1,h.2.1⟩),
    sub_zero]
  exact if_congr (step_shift_eq j a c) rfl rfl

end CatLib.WZW.TypeG

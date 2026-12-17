/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:57:51 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBVector
public import CatLib.Modular.WZW.CharacterShift

/-! # The shifted signed vector letters in type B

The only step that can leave the closed chamber is subtraction of
the short simple root when the spin coordinate is zero. It reflects
back to the starting point and contributes with a minus sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType QuantumGroup.Lusztig WeightModule.Weyl Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "J" => Bool × Fin n
local notation "U" => spinNode hn
local notation "L" => Weight (T) k
local notation "Z" => Equiv.symm (dynkinCoordinates (T))

theorem step_level_le (j : J) : (T).signedLevel (step j) ≤ 1 := by
  let a := vector hn (k := 1) le_rfl
  obtain ⟨i,hi,_⟩ := vector_step_index hn (k := 1) le_rfl j
  rw [← hi]
  exact (a.basis_bound (t := T) (T).signedLevel (T).signedLevel_simple i).trans
    (by
      change (T).signedLevel (fun i => (a.val i : ℤ)) ≤ 1
      rw [(T).signedLevel_cast]
      exact_mod_cast a.property)

theorem step_shift_eq (j : J) (a c : L) :
    (Z) (step j) + a.shifted = c.shifted ↔ c.degree = a.degree + step j := by
  rw [Weight.shifted_eq,Weight.shifted_eq,← add_assoc,add_left_inj,add_comm]
  change (Z) a.degree + (Z) (step j) = (Z) c.degree ↔ _
  rw [← lattice_add,Equiv.apply_eq_iff_eq,eq_comm]

private theorem nonnegative_shift (j : J) (a : L)
    (h : ¬ (j = (false,U) ∧ a.val (U) = 0)) (i : Fin n) :
    0 ≤ (T).dynkinCoordinates ((Z) (step j) + a.shifted) i := by
  rw [coordinates_add,Pi.add_apply, Equiv.apply_symm_apply,Weight.coordinates_shifted]
  by_cases e : i = (U)
  · subst i
    rcases j with ⟨_ | _,l⟩ <;>
      simp only [step,eps,Pi.neg_apply,Bool.false_eq_true,ite_false,ite_true,
        Prod.mk.injEq, true_and] at * <;> split_ifs <;> grind
  have he : i.val+1 ≠ n := fun h => e (Fin.ext (by simp [spinNode]; omega))
  rcases j with ⟨_ | _,l⟩ <;>
    simp only [step,eps,Pi.neg_apply,Bool.false_eq_true,ite_false,ite_true,he] <;>
    split_ifs <;> omega

theorem short_shift (a : L) (h : a.val (U) = 0) :
    (Z) (step (false,U)) + a.shifted =
      (T).onLattice ((T).weylEquiv ((T).wordEval [U])) a.shifted := by
  apply (T).dynkinCoordinates.injective
  rw [coordinates_add, Equiv.apply_symm_apply,(T).onLattice_word 0,degree_cons,degree_nil]
  change -eps (U) + (T).dynkinCoordinates a.shifted =
    (T).dynkinCoordinates a.shifted - (T).dynkinCoordinates a.shifted (U) • (T).cartan (U)
  rw [a.coordinates_shifted,h,Nat.cast_zero,zero_add,one_smul,short_degree hn,sub_eq_add_neg,add_comm]

theorem step_repr (j : J) (a c : L) :
    ((T).characterBasis k).repr ((T).shiftedRow k ((Z) (step j) + a.shifted)) c =
      (if c.degree = a.degree + step j then 1 else 0) -
        (if j = (false,U) ∧ a.val (U) = 0 ∧ c = a then 1 else 0) := by
  by_cases he : j = (false,U) ∧ a.val (U) = 0
  · obtain ⟨rfl,h⟩ := he
    have ne : c.degree ≠ a.degree + step (false,U) := by
      intro eq
      have e := congrFun eq (U)
      change (c.val (U) : ℤ) = (a.val (U) : ℤ) + -(eps (U) (U)) at e
      have hd : eps (U) (U) = 2 := by rw [short_degree hn,cartan_diag]
      rw [hd,h] at e
      omega
    rw [ite_eq_right ne,short_shift hn a h,shiftedRow_reflect,shiftedRow_shifted,
      map_neg,Finsupp.neg_apply,Basis.repr_self,Finsupp.single_apply]
    simp [h,eq_comm]
  rw [(T).shiftedRow_repr k _ (nonnegative_shift hn j a he)
    ((T).shiftedRow_bound k a _ (step_level_le hn j)),ite_eq_right
      (show ¬ (j = (false,U) ∧ a.val (U) = 0 ∧ c = a) from fun h => he ⟨h.1,h.2.1⟩),
    sub_zero]
  exact if_congr (step_shift_eq hn j a c) rfl rfl

end CatLib.WZW.TypeB

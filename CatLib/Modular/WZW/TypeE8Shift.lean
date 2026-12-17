/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:59:41 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Steps
public import CatLib.Modular.WZW.TypeE8Linkage
public import CatLib.Modular.WZW.CharacterShift

/-! # Folding the 240 root shifts of the E₈ adjoint

The negative simple roots contribute the ordinary chamber corrections.
Only the highest root can cross the affine wall. At level k it reflects
to the original character with negative sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType QuantumGroup.Lusztig WeightModule.Weyl Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {k : ℕ}
local notation "J" => Bool × Fin 120
local notation "L" => Weight E₈ k
local notation "Z" => Equiv.symm (dynkinCoordinates E₈)

theorem step_shift_eq (j : J) (a c : L) :
    (Z) (step j) + a.shifted = c.shifted ↔ c.degree = a.degree + step j := by
  rw [Weight.shifted_eq,Weight.shifted_eq,← add_assoc,add_left_inj,add_comm]
  change (Z) a.degree + (Z) (step j) = (Z) c.degree ↔ _
  rw [← lattice_add,Equiv.apply_eq_iff_eq,eq_comm]

def negativeSimple (i : Fin 8) : J := (false,⟨119-i.val,by omega⟩)

theorem negativeSimple_injective : Function.Injective negativeSimple := by
  intro i j
  revert i j
  decide +kernel

theorem negativeSimple_step : ∀ i, step (negativeSimple i) = -E₈.cartan i := by decide +kernel

private theorem step_lower : ∀ (j : J) (i : Fin 8), -1 ≤ step j i ∨
    (j = negativeSimple i ∧ step j i = -2) := by decide +kernel

private theorem nonnegative_shift (j : J) (a : L)
    (h : ¬ ∃ i, j = negativeSimple i ∧ a.val i = 0)
    (i : Fin 8) : 0 ≤ E₈.dynkinCoordinates ((Z) (step j) + a.shifted) i := by
  rw [coordinates_add,Pi.add_apply,Equiv.apply_symm_apply,Weight.coordinates_shifted]
  rcases step_lower j i with h|⟨e,t⟩
  · omega
  have he : a.val i ≠ 0 := fun hx => h ⟨i,e,hx⟩
  omega

theorem short_shift (a : L) (i : Fin 8) (h : a.val i = 0) :
    (Z) (-E₈.cartan i) + a.shifted =
      E₈.onLattice (E₈.weylEquiv (E₈.wordEval [i])) a.shifted := by
  apply E₈.dynkinCoordinates.injective
  rw [coordinates_add,Equiv.apply_symm_apply,E₈.onLattice_word 0,degree_cons,degree_nil]
  change -E₈.cartan i + E₈.dynkinCoordinates a.shifted =
    E₈.dynkinCoordinates a.shifted - E₈.dynkinCoordinates a.shifted i • E₈.cartan i
  rw [a.coordinates_shifted,h,Nat.cast_zero,zero_add,one_smul,sub_eq_add_neg,add_comm]

private theorem reflected (a c : L) (i : Fin 8) (h : a.val i = 0) (j : J)
    (he : step j = -E₈.cartan i) :
    (E₈.characterBasis k).repr (E₈.shiftedRow k ((Z) (step j) + a.shifted)) c =
      (if c.degree = a.degree + step j then 1 else 0) - (if c = a then 1 else 0) := by
  have ne : c.degree ≠ a.degree + step j := by
    intro eq
    have e := congrFun eq i
    rw [he,Pi.add_apply,Pi.neg_apply,cartan_diag] at e
    change (c.val i : ℤ) = (a.val i : ℤ) + -2 at e
    omega
  rw [ite_eq_right ne,he,short_shift a i h,shiftedRow_reflect,shiftedRow_shifted,
    map_neg,Finsupp.neg_apply,Basis.repr_self,Finsupp.single_apply]
  simp [eq_comm]

theorem adjoint_step : step (true,0) = fun i => (E₈.adjointLabel i : ℤ) := by
  rw [adjointLabel_E₈]
  decide +kernel

theorem adjoint_degree (hk : 2 ≤ k) : (adjoint hk).degree = step (true,0) := adjoint_step.symm

private theorem highest_step (a c : L) :
    (E₈.characterBasis k).repr (E₈.shiftedRow k ((Z) (step (true,0)) + a.shifted)) c =
      (if c.degree = a.degree + step (true,0) then 1 else 0) -
      (if E₈.level a.val = k ∧ c = a then 1 else 0) := by
  let b : Weight E₈ (k+2) := ⟨a.val + E₈.adjointLabel,by
    rw [level_add,level_adjointLabel]; exact Nat.add_le_add_right a.property _⟩
  have hb : E₈.level b.val = E₈.level a.val + 2 := by
    change E₈.level (a.val + E₈.adjointLabel) = _
    rw [level_add,level_adjointLabel]
  have hd : b.degree = a.degree + step (true,0) := by
    rw [adjoint_step]
    ext i
    simp [Weight.degree,b]
  have hs : (Z) (step (true,0)) + a.shifted = b.shifted := by
    rw [Weight.shifted_eq,Weight.shifted_eq,← add_assoc,add_comm ((Z) (step _))]
    change (Z) a.degree + (Z) (step _) + _ = (Z) b.degree + _
    rw [← lattice_add,hd]
  rw [hs,← hd]
  have ha := a.property
  by_cases h : E₈.level b.val ≤ k
  · let d : L := ⟨b.val,h⟩
    have he : c.degree = b.degree ↔ d = c :=
      ⟨fun e => Weight.degree_injective e.symm,fun e => (congrArg Weight.degree e).symm⟩
    rw [show b.shifted = d.shifted from rfl,shiftedRow_shifted,Basis.repr_self,
      Finsupp.single_apply,ite_eq_right (show ¬(E₈.level a.val = k ∧ c = a) by omega),sub_zero]
    exact if_congr he.symm rfl rfl
  have ne : c.degree ≠ b.degree := by
    intro e
    have he : c.val = b.val := by
      ext i
      exact Nat.cast_injective (R := ℤ) (congrFun e i)
    exact h (he ▸ c.property)
  rw [ite_eq_right ne,zero_sub]
  change (E₈.characterBasis k).repr (E₈.shiftedRow k (E₈.shiftWeight b.val)) c = _
  rw [shiftedRow_shiftWeight]
  by_cases h₀ : E₈.level a.val = k
  · rw [E₈.character_second_pair k a b h₀ rfl,← characterBasis_apply,map_neg,Finsupp.neg_apply,
      Basis.repr_self,Finsupp.single_apply]
    simp [h₀,eq_comm]
  rw [character_first_wall _ _ _ (by omega)]
  simp [h₀]

theorem step_repr (j : J) (a c : L) :
    (E₈.characterBasis k).repr (E₈.shiftedRow k ((Z) (step j) + a.shifted)) c =
      (if c.degree = a.degree + step j then 1 else 0) -
        (∑ i, if j = negativeSimple i ∧ a.val i = 0 ∧ c = a then 1 else 0) -
        (if j = (true,0) ∧ E₈.level a.val = k ∧ c = a then 1 else 0) := by
  by_cases ht : j = (true,0)
  · subst j
    rw [highest_step]
    simp [negativeSimple]
  rw [ite_eq_right (show ¬ (j = (true,0) ∧ E₈.level a.val = k ∧ c = a) from fun e => ht e.1),sub_zero]
  by_cases hn : ∃ i, j = negativeSimple i ∧ a.val i = 0
  · obtain ⟨i,rfl,h⟩ := hn
    rw [reflected a c i h _ (negativeSimple_step i),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [h]
    exact fun m _ hm => ite_eq_right (fun he => hm (negativeSimple_injective he.1.symm))
  rw [E₈.shiftedRow_repr k _ (nonnegative_shift j a hn) (E₈.shiftedRow_bound k a _
      (step_level_le_one j ht)),
    Finset.sum_eq_zero (fun i _ => ite_eq_right (fun he => hn ⟨i,he.1,he.2.1⟩)),sub_zero]
  exact if_congr (step_shift_eq j a c) rfl rfl

end CatLib.WZW.TypeE8

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:12:17 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFLetterBounds
public import CatLib.Modular.WZW.CharacterShift

/-! # Signed short-root translations in F₄

Subtracting a short simple root on its corresponding chamber wall
reflects back to the initial shifted point with a minus sign. No
other short-root step leaves the shifted closed chamber.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType QuantumGroup.Lusztig WeightModule.Weyl Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : ℕ}
local notation "J" => Bool × Fin 12
local notation "L" => Weight F₄ k
local notation "Z" => Equiv.symm (dynkinCoordinates F₄)

theorem step_shift_eq (j : J) (a c : L) :
    (Z) (step j) + a.shifted = c.shifted ↔ c.degree = a.degree + step j := by
  rw [Weight.shifted_eq,Weight.shifted_eq,← add_assoc,add_left_inj,add_comm]
  change (Z) a.degree + (Z) (step j) = (Z) c.degree ↔ _
  rw [← lattice_add,Equiv.apply_eq_iff_eq,eq_comm]

private theorem step_lower : ∀ (j : J) (i : Fin 4), -1 ≤ step j i ∨
    (j = (false,11) ∧ i = 2 ∧ step j i = -2) ∨
    (j = (false,10) ∧ i = 3 ∧ step j i = -2) := by decide +kernel

private theorem nonnegative_shift (j : J) (a : L)
    (h₂ : ¬ (j = (false,11) ∧ a.val 2 = 0)) (h₃ : ¬ (j = (false,10) ∧ a.val 3 = 0))
    (i : Fin 4) : 0 ≤ F₄.dynkinCoordinates ((Z) (step j) + a.shifted) i := by
  rw [coordinates_add,Pi.add_apply,Equiv.apply_symm_apply,Weight.coordinates_shifted]
  rcases step_lower j i with h|⟨e,rfl,h⟩|⟨e,rfl,h⟩
  · omega
  · have he : a.val 2 ≠ 0 := fun hx => h₂ ⟨e,hx⟩
    rw [h]
    omega
  · have he : a.val 3 ≠ 0 := fun hx => h₃ ⟨e,hx⟩
    rw [h]
    omega

theorem short_shift (a : L) (i : Fin 4) (h : a.val i = 0) :
    (Z) (-F₄.cartan i) + a.shifted =
      F₄.onLattice (F₄.weylEquiv (F₄.wordEval [i])) a.shifted := by
  apply F₄.dynkinCoordinates.injective
  rw [coordinates_add,Equiv.apply_symm_apply,F₄.onLattice_word 0,degree_cons,degree_nil]
  change -F₄.cartan i + F₄.dynkinCoordinates a.shifted =
    F₄.dynkinCoordinates a.shifted - F₄.dynkinCoordinates a.shifted i • F₄.cartan i
  rw [a.coordinates_shifted,h,Nat.cast_zero,zero_add,one_smul,sub_eq_add_neg,add_comm]

private theorem reflected (a c : L) (i : Fin 4) (h : a.val i = 0) (j : J)
    (he : step j = -F₄.cartan i) :
    (F₄.characterBasis k).repr (F₄.shiftedRow k ((Z) (step j) + a.shifted)) c =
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

theorem step_repr (j : J) (a c : L) :
    (F₄.characterBasis k).repr (F₄.shiftedRow k ((Z) (step j) + a.shifted)) c =
      (if c.degree = a.degree + step j then 1 else 0) -
        (if j = (false,11) ∧ a.val 2 = 0 ∧ c = a then 1 else 0) -
        (if j = (false,10) ∧ a.val 3 = 0 ∧ c = a then 1 else 0) := by
  by_cases h₂ : j = (false,11) ∧ a.val 2 = 0
  · obtain ⟨rfl,h⟩ := h₂
    rw [reflected a c 2 h (false,11) (congrArg Neg.neg short_degree₂)]
    simp [h]
  by_cases h₃ : j = (false,10) ∧ a.val 3 = 0
  · obtain ⟨rfl,h⟩ := h₃
    rw [reflected a c 3 h (false,10) (congrArg Neg.neg short_degree₃)]
    simp [h]
  rw [F₄.shiftedRow_repr k _ (nonnegative_shift j a h₂ h₃) (F₄.shiftedRow_bound k a _
      (step_level_le j)),
    ite_eq_right (show ¬ (j = (false,11) ∧ a.val 2 = 0 ∧ c = a) from fun h => h₂ ⟨h.1,h.2.1⟩),
    ite_eq_right (show ¬ (j = (false,10) ∧ a.val 3 = 0 ∧ c = a) from fun h => h₃ ⟨h.1,h.2.1⟩),
    sub_zero,sub_zero]
  exact if_congr (step_shift_eq j a c) rfl rfl

end CatLib.WZW.TypeF

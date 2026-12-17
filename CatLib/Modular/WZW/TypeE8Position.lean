/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:03:22 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Phase
public import CatLib.Modular.WZW.TypeE8Parents

/-! # Positions of positive E₈ shifts

The phase exponent has a strictly positive height term plus a
nonnegative linear form in the label. A componentwise comparison of
root coordinates therefore controls the whole alcove at every level.
-/

@[expose] public section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
variable {k : ℕ}

theorem simpleCoeff_nonnegative : ∀ i j, 0 ≤ simpleCoeff i j := by decide +kernel

theorem position_eq (a : Weight .E₈ k) (i : Fin 120) :
    position a.val i = (stepSize i : ℤ) + ∑ j, simpleCoeff i j * (a.val j : ℤ) := by
  have ht : ∀ i, (stepSize i : ℤ) = ∑ j, simpleCoeff i j := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    decide +kernel
  rw [ht]
  simp [position,rootPair,Fin.sum_univ_succ]
  ring

theorem position_positive (a : Weight .E₈ k) (i : Fin 120) :
    0 < position a.val i := by
  rw [position_eq]
  have hs := (show ∀ i, 0 < stepSize i from by decide) i
  exact add_pos_of_pos_of_nonneg (by omega) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (simpleCoeff_nonnegative _ _) (by omega))

theorem position_zero (a : Weight .E₈ k) :
    position a.val 0 = (E₈.level a.val : ℤ) + 29 := by
  rw [level_eq]
  norm_num [position,rootPair,simpleCoeff]
  ring

private abbrev Below (i j : Fin 120) : Prop :=
  stepSize i < stepSize j ∧ ∀ q, simpleCoeff i q ≤ simpleCoeff j q

private theorem lt_of_below (a : Weight .E₈ k) {i j : Fin 120} (h : Below i j) :
    position a.val i < position a.val j := by
  rw [position_eq,position_eq]
  exact add_lt_add_of_lt_of_le (by exact_mod_cast h.1) (Finset.sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_right (h.2 q) (by omega))

theorem position_lt_top (a : Weight .E₈ k) (i : Fin 120) (h : i ≠ 0) :
    position a.val i < position a.val 0 := by
  exact lt_of_below a ((show ∀ i, i ≠ 0 → Below i 0 by decide +kernel) i h)

theorem position_bound (a : Weight .E₈ k) (i : Fin 120) :
    position a.val i < (E₈.shiftedLevel k : ℤ) := by
  have ha := a.property
  have h : position a.val i ≤ position a.val 0 := by
    by_cases hi : i = 0
    · rw [hi]
    exact (position_lt_top a i hi).le
  rw [position_zero] at h
  rw [shiftedLevel,show E₈.dualCoxeter = 30 from by decide]
  omega

theorem position_67 (a : Weight .E₈ k) :
    position a.val 6 - position a.val 7 = (a.val 2 : ℤ) - a.val 1 := by
  norm_num [position,rootPair,simpleCoeff]
  ring

theorem position_69 (a : Weight .E₈ k) :
    position a.val 6 - position a.val 9 =
      (a.val 0 : ℤ) + a.val 2 + 1 - a.val 1 := by
  norm_num [position,rootPair,simpleCoeff]
  ring

private theorem bounds : ∀ j : Fin 120, j ≠ 0 →
    (j ≠ 1 → Below j 1) ∧
    (0 ≤ eps j 7 → j ≠ 2 → Below j 2) ∧
    (0 ≤ eps j 7 → 0 ≤ eps j 6 → j ≠ 3 → Below j 3) ∧
    (0 ≤ eps j 7 → 0 ≤ eps j 6 → 0 ≤ eps j 5 → j ≠ 4 → Below j 4) ∧
    (0 ≤ eps j 7 → 0 ≤ eps j 6 → 0 ≤ eps j 5 → 0 ≤ eps j 4 → j ≠ 5 → Below j 5) ∧
    (0 ≤ eps j 7 → 0 ≤ eps j 6 → 0 ≤ eps j 5 → 0 ≤ eps j 4 → 0 ≤ eps j 3 → j ≠ 6 → j ≠ 7 → j ≠ 9 → Below j 6) ∧
    (0 ≤ eps j 7 → 0 ≤ eps j 6 → 0 ≤ eps j 5 → 0 ≤ eps j 4 → 0 ≤ eps j 3 → j ≠ 6 → j ≠ 7 → Below j 7) ∧
    (0 ≤ eps j 7 → 0 ≤ eps j 6 → 0 ≤ eps j 5 → 0 ≤ eps j 4 → 0 ≤ eps j 3 → 0 ≤ eps j 2 → j ≠ 6 → j ≠ 9 → Below j 9) := by
  decide +kernel

theorem position_dichotomy (a : Weight .E₈ k)
    (i : Fin 120) (hi : i ∈ newIndices a) (hi0 : i ≠ 0) (hi9 : i.val ≤ 9)
    (j : Fin 120) (hj : ∀ q, 0 ≤ a.degree q + eps j q) (hj0 : j ≠ 0)
    (h : position a.val i ≤ position a.val j) :
    i = j ∨ (i = 6 ∧ j = 7 ∧ a.val 2 = 1) ∨ (i = 7 ∧ j = 6 ∧ a.val 1 = 1) ∨
      (i = 9 ∧ j = 6 ∧ 1 ≤ a.val 1 ∧ a.val 1 ≤ 2) := by
  by_cases he : i = j
  · exact Or.inl he
  have ne : j ≠ i := Ne.symm he
  have hz (q : Fin 8) (hq : a.val q = 0) : 0 ≤ eps j q := by
    simpa [Weight.degree,hq] using hj q
  have notBelow (hb : Below j i) := (lt_of_below a hb).not_ge h
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b9⟩ := bounds j hj0
  rw [mem_newIndices] at hi
  rcases hi with rfl | ⟨rfl,_⟩ | ⟨rfl,h7,_⟩ | ⟨rfl,h7,h6,_⟩ |
    ⟨rfl,h7,h6,h5,_⟩ | ⟨rfl,h7,h6,h5,h4,_⟩ |
    ⟨rfl,h7,h6,h5,h4,h3,h1⟩ | ⟨rfl,h7,h6,h5,h4,h3,h2⟩ |
    ⟨rfl,h7,h6,h5,h4,h3,h2,h0⟩ | ⟨rfl,_⟩
  · contradiction
  · exact (notBelow (b1 ne)).elim
  · exact (notBelow (b2 (hz 7 h7) ne)).elim
  · exact (notBelow (b3 (hz 7 h7) (hz 6 h6) ne)).elim
  · exact (notBelow (b4 (hz 7 h7) (hz 6 h6) (hz 5 h5) ne)).elim
  · exact (notBelow (b5 (hz 7 h7) (hz 6 h6) (hz 5 h5) (hz 4 h4) ne)).elim
  · by_cases ej : j = 7
    · subst j
      have hp := hj 2
      simp [Weight.degree,eps_7] at hp
      have := position_67 a
      exact Or.inr (Or.inl ⟨rfl,rfl,by omega⟩)
    by_cases ek : j = 9
    · subst j
      have hp := hj 0
      simp [Weight.degree,eps_9] at hp
      have := position_69 a
      omega
    exact (notBelow (b6 (hz 7 h7) (hz 6 h6) (hz 5 h5) (hz 4 h4) (hz 3 h3) ne ej ek)).elim
  · by_cases ej : j = 6
    · subst j
      have hp := hj 1
      simp [Weight.degree,eps_6] at hp
      have := position_67 a
      exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega⟩))
    exact (notBelow (b7 (hz 7 h7) (hz 6 h6) (hz 5 h5) (hz 4 h4) (hz 3 h3) ej ne)).elim
  · by_cases ej : j = 6
    · subst j
      have hp := hj 1
      simp [Weight.degree,eps_6] at hp
      have := position_69 a
      exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,by omega,by omega⟩))
    exact (notBelow (b9 (hz 7 h7) (hz 6 h6) (hz 5 h5) (hz 4 h4) (hz 3 h3)
      (hz 2 h2) ej ne)).elim
  · omega

end CatLib.WZW.TypeE8

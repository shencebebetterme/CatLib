/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:11:45 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFLetterBounds

/-! # Ordering the short-root phases in F₄

The six roots of level one have strictly decreasing positions in the
order of the short-root table. The first four also dominate every root
of level zero. All exponents here are below the period of the phase.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem position_order (a : Fin 4 → ℕ) :
    position a 7 < position a 5 ∧ position a 5 < position a 3 ∧
    position a 3 < position a 2 ∧ position a 2 < position a 1 ∧
    position a 1 < position a 0 := by
  simp only [position, simpleCoeff, Matrix.cons_val]
  omega

theorem position_lower (a : Fin 4 → ℕ) (i : Fin 12) (h : 3 < i) :
    position a i < position a 3 := by
  fin_cases i <;> simp [position,simpleCoeff] <;> first | omega | exact absurd h (by decide)

theorem position_lt (a : Fin 4 → ℕ) {i j : Fin 12} (h : i < j)
    (hi : F₄.signedLevel (eps i) = 1) (hj : F₄.signedLevel (eps j) = 1) :
    position a j < position a i := by
  have := position_order a
  rw [eps_level_one_iff] at hi hj
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | omega

theorem letter_injOn (k : ℕ) (a : Weight .F₄ k) :
    Set.InjOn (letter k a.val) {j | F₄.signedLevel (eps j) = 1} := by
  intro i hi j hj e
  rw [letter_eq,letter_eq] at e
  have h₁ := position_bounds k a i
  have h₂ := position_bounds k a j
  have hp := (v_primitive k).pow_inj (by omega) (by omega) e
  rcases lt_trichotomy i j with h|h|h
  · exact ((position_lt _ h hi hj).ne hp.symm).elim
  · exact h
  · exact ((position_lt _ h hj hi).ne hp).elim

theorem position_shift (a b : Fin 4 → ℕ) (i : Fin 12)
    (h : (fun j => (b j : ℤ)) = (fun j => (a j : ℤ)) + eps i) (j : Fin 12) :
    (position b j : ℤ) = position a j + twicePair (eps i) j := by
  rw [position,position,twicePair]
  push_cast
  have e (l : Fin 4) : (b l : ℤ) = (a l : ℤ) + eps i l := congrFun h l
  rw [e,e,e,e]
  ring

theorem letter_shift (k : ℕ) (a b : Fin 4 → ℕ) (i : Fin 12)
    (h : (fun j => (b j : ℤ)) = (fun j => (a j : ℤ)) + eps i) (j : Fin 12) :
    letter k b j = letter k a j * v k ^ twicePair (eps i) j := by
  rw [letter_eq,letter_eq,← zpow_natCast,position_shift a b i h j,zpow_add₀ (v_ne_zero k),
    zpow_natCast]

end CatLib.WZW.TypeF

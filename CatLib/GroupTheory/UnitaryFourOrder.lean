/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:28:29 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryCoprimeCenter
public import CatLib.GroupTheory.UnitaryFrames
public import Mathlib.GroupTheory.Index

/-! # Orders of the small projective special unitary groups over the field of order four

Counting orthonormal frames gives the order of the full unitary group.
Every nonzero scalar has norm one, so the determinant has image of order
three. In dimensions coprime to three the special unitary center is trivial.
-/

@[expose] public section
namespace CatLib.Unitary
open Matrix Subgroup

/-- Frame recursion specialized to the field of order four. -/
def fourUnitaryOrder : ℕ → ℕ
  | 0 => 1
  | n+1 => (fourNormCounts (n+1)).2 * fourUnitaryOrder n

variable {F : Type*} [Field F] [Finite F] [StarRing F]
    (card : Nat.card F = 4) (star_pow : ∀ t : F, star t = t^2)
include card star_pow

/-- The frame count computes the cardinality of U(n,2) for all n. -/
theorem card_unitary_four (n : ℕ) :
    Nat.card (unitaryGroup (Fin n) F) = fourUnitaryOrder n := by
  induction n with
  | zero =>
    have : Subsingleton (unitaryGroup (Fin 0) F) := ⟨fun x y => by
      apply Subtype.ext
      ext i
      exact i.elim0⟩
    exact Nat.card_unique
  | succ n ih =>
    rw [card_unitary_succ (Q := 2) le_rfl card star_pow, (card_normFiber_four card star_pow _).2,
      ih, fourUnitaryOrder]

/-- The special unitary group is the kernel of the surjective determinant. -/
theorem card_special_four {n : ℕ} (hn : 0 < n) :
    Nat.card (specialUnitaryGroup (Fin n) F) * 3 = fourUnitaryOrder n := by
  let f : unitaryGroup (Fin n) F →* Fˣ :=
    (detMonoidHom.comp (unitaryGroup (Fin n) F).subtype).toHomUnits
  have onto : Function.Surjective f := by
    intro t
    let i : Fin n := ⟨0, hn⟩
    let d (j : Fin n) : F := if j = i then t.val else 1
    have unit : diagonal d ∈ unitaryGroup (Fin n) F := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, diagonal_eq_one]
      funext j
      by_cases h : j = i
      · simp [d, h, norm_one_of_card_four card star_pow t.ne_zero]
      simp [d, h]
    refine ⟨⟨diagonal d, unit⟩, Units.ext ?_⟩
    change (diagonal d).det = t.val
    simp [det_diagonal, d]
  let e : f.ker ≃ specialUnitaryGroup (Fin n) F := {
    toFun u := ⟨u.val.val, mem_specialUnitaryGroup_iff.mpr
      ⟨u.val.property, congrArg Units.val (MonoidHom.mem_ker.mp u.property)⟩⟩
    invFun v := ⟨⟨v.val, (mem_specialUnitaryGroup_iff.mp v.property).1⟩,
      MonoidHom.mem_ker.mpr (Units.ext (mem_specialUnitaryGroup_iff.mp v.property).2)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Subgroup.card_ker_mul_card_of_surjective onto
  rw [Nat.card_congr e, Nat.card_units, card, card_unitary_four card star_pow] at h
  exact h

/-- Over the field of order four, no central quotient factor remains in
dimensions coprime to three. -/
theorem card_psu_four {n : ℕ} (hn : 3 ≤ n) (cop : n.Coprime 3) :
    Nat.card (specialUnitaryGroup (Fin n) F ⧸ center (specialUnitaryGroup (Fin n) F)) =
      fourUnitaryOrder n / 3 := by
  rw [← index_eq_card, center_eq_bot_of_coprime (Q := 2) le_rfl card star_pow hn cop,
    index_bot, ← card_special_four card star_pow (show 0 < n by omega),
    Nat.mul_div_cancel _ (by decide)]

/-- Order of PSU₄(2). -/
theorem card_psu_four_two :
    Nat.card (specialUnitaryGroup (Fin 4) F ⧸ center (specialUnitaryGroup (Fin 4) F)) =
      25920 := by
  rw [card_psu_four card star_pow (by decide) (by decide)]
  rfl

/-- Order of PSU₅(2). -/
theorem card_psu_five_two :
    Nat.card (specialUnitaryGroup (Fin 5) F ⧸ center (specialUnitaryGroup (Fin 5) F)) =
      13685760 := by
  rw [card_psu_four card star_pow (by decide) (by decide)]
  rfl

end CatLib.Unitary

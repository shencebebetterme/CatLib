/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:07:15 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.PolynomialRows
public import CatLib.NumberTheory.TwelfthRoots.Elimination
import Mathlib.Tactic.LinearCombination

/-! # Finite certificates for the scalar pentagon

A certificate consists of a linear combination of the seven contractions,
allowing monomial multipliers. Every sum is recalculated over the integers.
The decoder is total and any input yields a true consequence of the
pentagon. A certificate is accepted only if subtraction of the claimed
polynomial leaves an exact cancellation.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000


open TwelfthRoot
namespace Certificate

/-- Low three bits select the contraction. Subsequent pairs of bits are
channel indices, starting with the first argument. -/
def equation (n : ℕ) : Contraction :=
  let a := Cell.label (n / 8)
  let b := Cell.label (n / 32)
  let c := Cell.label (n / 128)
  let d := Cell.label (n / 512)
  match n % 8 with
  | 0 => .cup a b
  | 1 => .cap a b
  | 2 => .trace a b
  | 3 => .left a b c d
  | 4 => .right a b c d
  | 5 => .middle a b c d
  | _ => .pentagon a b c d (Cell.label (n / 2048)) (Cell.label (n / 8192))


/-- Force the integer argument once before reconstructing a row. This
allows the reduction of several weighted copies to share the same row. -/
def row (X : Spectrum) : ℕ → Poly
  | 0 => X.row (equation 0)
  | n+1 => X.row (equation (n+1))

theorem row_eq (X : Spectrum) (n : ℕ) : row X n = X.row (equation n) := by
  cases n <;> rfl

/-- The scalar `t C` obeys d² = 1 − 4d. The lower fifteen bits
select the contraction. Multipliers use base 257 to store the 256
possible recoupling indices and the empty digit. -/
def system (X : Spectrum) : Equations where
  relation := ⟨1,-4⟩
  row := row X
  stride := 32768
  weight := Term.multiplier 257

theorem solution {M : Matrices} {t : ℂ} {X : Spectrum} (u : X.Matches M t) :
    (system X).Solution (t * M.C) (Spectrum.value M t) := by
  have p (n : ℕ) : Spectrum.read M t (row X n) = 0 := by
    rw [row_eq,u.row]
  refine ⟨?_,p⟩
  simp only [Quadratic.Holds,system,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
  linear_combination u.quadratic

end Certificate
end CatLib.RankFour.TwoDTwo

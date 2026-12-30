/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:58:39 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Moves

/-! # Tetrahedral orbits and the fixed-point conditions

Use a lexicographically least even permutation to represent each orbit.
If an even symmetry fixes the labels but changes the scalar, its coefficient
must vanish. We test the two possible consecutive triples and the double
transposition on two repeated pairs.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000


namespace Cell

/-- Four channel labels as base-four digits. -/
def digit (i : Copy) := 2 * i.1.toNat + i.2.toNat

def label (i : ℕ) : Copy :=
  match i % 4 with
  | 0 => (false,false)
  | 1 => (false,true)
  | 2 => (true,false)
  | _ => (true,true)

def code (a : Cell) : ℕ := ((digit a.i * 4 + digit a.j) * 4 + digit a.k) * 4 + digit a.l

def ofCode (n : ℕ) : Cell := ⟨label (n / 64),label (n / 16),label (n / 4),label n⟩

@[simp] theorem ofCode_code (a : Cell) : ofCode a.code = a := by
  obtain ⟨i,j,k,l⟩ := a
  exact (show ∀ i j k l, ofCode (code ⟨i,j,k,l⟩) = ⟨i,j,k,l⟩ by decide +kernel) i j k l

/-- False rotates by R and true rotates by S. -/
def walk (a : Cell) : List Bool → Cell
  | [] => a
  | false :: l => walk a.R l
  | true :: l => walk a.S l

def turns : ℕ → List Bool
  | 1 => [false]
  | 2 => [true]
  | 3 => [false,false]
  | 4 => [false,true]
  | 5 => [true,false]
  | 6 => [true,true]
  | 7 => [false,false,true]
  | 8 => [false,true,false]
  | 9 => [false,true,true]
  | 10 => [false,false,true,false]
  | 11 => [false,false,true,true]
  | _ => []

/-- One hexadecimal digit per tuple in base-four order, starting at
the least significant digit. The digit selects a word of even rotations
taking that tuple to a least representative. Only the action of the
chosen word is used, so the proofs do not depend on a minimality test. -/
def route (a : Cell) : List Bool :=
  let table : ℕ := 0x33357775877588711bb417755775587111b411b45175557111141114411455103332233a887a88806bb0033a577a58799bb411b44175557991b411144114451063322332223aa8806630033a223aa88096b006b0003aa57999b999b441144410663226322232222066600632223a222006600660003aa220996009600060000
  turns ((table >>> (4 * a.code)) % 16)

def base (a : Cell) := a.walk a.route

end Cell

namespace Spectrum
open TwelfthRoot
variable (X : Spectrum)

def weight (a : Cell) : List Bool → ℕ
  | [] => 0
  | false :: l => X.weightR a + weight a.R l
  | true :: l => X.weightS a + weight a.S l

def fixed (a : Cell) (l : List Bool) : Bool :=
  a.walk l != a || (X.weight a l) % 12 == 0

def support (a : Cell) : Bool :=
  X.live a && X.fixed a [true] && X.fixed a [false,true] && X.fixed a [false,true,true]

namespace Matches
variable {X} {M : Matrices} {t : ℂ} (u : X.Matches M t)
include u

theorem walk (a : Cell) (l : List Bool) :
    a.val M t = phase (X.weight a l) * (a.walk l).val M t := by
  induction l generalizing a with
  | nil => simp [weight,Cell.walk]
  | cons v l ih =>
    cases v
    · rw [weight,Cell.walk,add,mul_assoc,← ih,u.R a]
    rw [weight,Cell.walk,add,mul_assoc,← ih,u.S a]

theorem fixed {a : Cell} (nz : a.val M t ≠ 0) (l : List Bool) : X.fixed a l = true := by
  by_cases h : a.walk l = a
  · have e := u.walk a l
    rw [h] at e
    have v : phase (X.weight a l) = phase 0 :=
      mul_right_cancel₀ nz (by rw [zero,one_mul]; exact e.symm)
    have w : X.weight a l % 12 = 0 := phase_eq.mp v
    simp [Spectrum.fixed,w]
  simp [Spectrum.fixed,h]

theorem support {a : Cell} (nz : a.val M t ≠ 0) : X.support a = true := by
  simp only [Spectrum.support,u.live nz,u.fixed nz,Bool.and_self]

theorem reduce (a : Cell) :
    a.val M t = if X.support a.base then
      phase (X.weight a a.route) * a.base.val M t else 0 := by
  rw [u.walk a a.route]
  split
  · rfl
  next h =>
    have z : a.base.val M t = 0 := by
      by_contra n
      exact h (u.support n)
    rw [Cell.base] at z
    rw [z,mul_zero]

end Matches
end Spectrum
end CatLib.RankFour.TwoDTwo

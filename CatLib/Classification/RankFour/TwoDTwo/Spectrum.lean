/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:53:07 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Diagram
public import CatLib.NumberTheory.TwelfthRoots

/-! # Finite spectral parameters of a 2D2 realization

A sign bit records a factor of minus one. The slide has fixed square
on either multiplicity space. Multiplying the odd rotation by its
slide, then correcting the two signs, leaves a cube root of unity.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

open TwelfthRoot

structure Spectrum where
  line : Bool
  skew : Bool
  transpose : Bool
  split : Bool
  lower : Bool
  upper : Bool
  angle : Copy → Fin 3

namespace Spectrum

def minus (b : Bool) : ℕ := if b then 6 else 0

theorem phase_minus (b : Bool) : phase (minus b) = if b then -1 else 1 := by
  cases b <;> simp [minus]

theorem phase_minus_sq (b : Bool) : phase (minus b) * phase (minus b) = 1 := by
  cases b <;> simp [phase_minus]

theorem minus_xor (a b : Bool) :
    phase (minus (a ^^ b)) = phase (minus a) * phase (minus b) := by
  cases a <;> cases b <;> simp [phase_minus]

theorem minus_injective : Function.Injective fun b => phase (minus b) := by
  rintro (_|_) (_|_) h <;> first | rfl | norm_num [phase_minus] at h

theorem sign_bit {x : ℂ} (sq : x * x = 1) : ∃ b : Bool, phase (minus b) = x := by
  obtain e|e := sq_eq_one_iff.mp ((pow_two _).trans sq)
  · exact ⟨false,zero.trans e.symm⟩
  exact ⟨true,sixth.trans e.symm⟩

variable (X : Spectrum)

def ℓ (g : Bool) : ℕ := minus (g && X.line)
def e (g : Bool) : ℕ := minus (g && X.skew)
def sign (g : Bool) : Bool := (g && X.line) ^^ X.transpose
def cross (g : Bool) : Bool := X.skew || X.sign g
def color (i : Copy) : Bool :=
  if i.1 then if i.2 then X.upper else X.lower else i.2 && X.split
def χ (i : Copy) : ℕ := (if i.1 && X.line then 3 else 0) + minus (X.color i)
def β (i : Copy) : ℕ :=
  opposite (minus X.transpose + X.e i.1 + if i.1 then X.χ i else 0) + 4 * (X.angle i).val
def mate (i : Copy) : Copy := (i.1,i.2 ^^ X.cross i.1)
def p (i : Copy) : ℕ := if i.2 then X.ℓ i.1 + minus X.transpose else 0
/-- Exponent of the phase of the second pairing relative to the signed vacuum. -/
def q (i : Copy) : ℕ := X.ℓ i.1 + minus X.transpose + opposite (X.β i + X.p i)
def w (i j k : Copy) : ℕ := minus (i.1 && j.1 && k.1 && X.line)
def act (i j : Copy) : ℕ := if i.1 then X.χ j else 0
def twist (i j : Copy) : ℕ := minus (i.1 && j.1 && X.line)

/-- The preferred odd square root is placed first. The two eigenlines
have matching corrected rotations whenever the pairing exchanges them. -/
def admissible : Bool :=
  (!X.lower || X.upper) &&
  (([false,true] : List Bool).all fun g => !X.cross g ||
    (X.color (g,true) == (X.color (g,false) ^^ X.skew) &&
      X.angle (g,true) == X.angle (g,false)))

@[simp] theorem mate_mate (i : Copy) : X.mate (X.mate i) = i := by
  simp [mate]

@[simp] theorem mate_fst (i : Copy) : (X.mate i).1 = i.1 := rfl

end Spectrum
end CatLib.RankFour.TwoDTwo

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:42 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols

/-! # The harmonic quartic in the multiplicity-six associator -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Harmonic
open Matrix Coeff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Idx := Fin 2
abbrev Four := Idx → Idx → Idx → Idx → ℂ

/-- The matrix relation on the last four indices of the core. -/
def Preserves (U : Mat) (n : ℕ) : Prop :=
  ∀ i j k l : Fin 2,
    (∑ a : Fin 2, ∑ b : Fin 2, U i a * U j b *
      value .six (matrixEntry n a b k l)) =
    ∑ a : Fin 2, ∑ b : Fin 2, value .six (matrixEntry n i j a b) *
      (U a k * U b l)

/-- Symmetric tensor with polynomial `4xy(y²-x²)`. -/
def quartic (i j k l : Idx) : ℂ :=
  if i.val+j.val+k.val+l.val = 1 then -1 else
    if i.val+j.val+k.val+l.val = 3 then 1 else 0

def Sine (U : Mat) : Prop :=
  ∀ i j k l : Idx,
    (∑ a, ∑ b, U i a * U j b * quartic a b k l) =
      ∑ a, ∑ b, quartic i j a b * (U a k * U b l)

private theorem entry_expansion : ∀ (n : Fin 3) (i j k l : Idx),
    matrixEntry n i j k l =
      (if i = j ∧ k = l then matrixEntry n 0 0 1 1 else 0) +
      (if i = k ∧ j = l then matrixEntry n 0 1 0 1 else 0) +
      (if i = l ∧ j = k then matrixEntry n 0 1 1 0 else 0) +
      (if i.val+j.val+k.val+l.val = 1 then -matrixEntry n 0 1 1 1 else
        if i.val+j.val+k.val+l.val = 3 then matrixEntry n 0 1 1 1 else 0) := by
  decide +kernel

private theorem at_residue (n i j k l : ℕ) :
    matrixEntry (n%3) i j k l = matrixEntry n i j k l := by
  simp only [matrixEntry,Nat.mod_mod]

private theorem value_neg (r : R) : value .six (-r) = -value .six r := by
  have q := value_add .six (-r) r
  rw [neg_add_cancel,value_zero] at q
  exact eq_neg_of_add_eq_zero_left q.symm

def amplitude (n : ℕ) : ℂ := value .six (matrixEntry n 0 1 1 1)

theorem amplitude_ne : amplitude 1 ≠ 0 := by
  have q : matrixEntry 1 0 1 1 1 = ((0,(-9,-1)),(0,(9,1))) := by decide +kernel
  have e : amplitude 1 = (omega-1) * ((9 + t .six : ℝ) : ℂ) *
      (Real.sqrt (3 * t .six) : ℂ) := by
    rw [amplitude,q]
    norm_num [Coeff.value,Coeff.realPart,Coeff.ground]
    ring
  have nz : omega - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro a
    have b := omega_square
    rw [a] at b
    norm_num at b
  rw [e]
  have v := t_pos .six
  exact mul_ne_zero (mul_ne_zero nz (Complex.ofReal_ne_zero.mpr (by positivity)))
    (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Three orthogonal contractions and one harmonic coefficient. -/
theorem entry (n : ℕ) (i j k l : Idx) :
    value .six (matrixEntry n i j k l) =
      (if i = j ∧ k = l then value .six (matrixEntry n 0 0 1 1) else 0) +
      (if i = k ∧ j = l then value .six (matrixEntry n 0 1 0 1) else 0) +
      (if i = l ∧ j = k then value .six (matrixEntry n 0 1 1 0) else 0) +
      amplitude n * quartic i j k l := by
  let r : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
  have e := entry_expansion r i j k l
  simp only [r,at_residue] at e
  rw [e]
  simp only [value_add,amplitude,quartic]
  split_ifs <;> simp [value_zero,value_neg]

end CatLib.IzumiXu.Harmonic

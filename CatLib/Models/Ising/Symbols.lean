/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Ising fusion, associator and braiding coefficients

The labels in order are the unit, the fermion and the spin object. In the
unitary Ising gauge the three-spin associator on the spin output is the
normalized Hadamard matrix. We check both hexagons and the pentagon in ℂ using
exact phases, including the zero entries for absent fusion channels.
-/

@[expose] public section
noncomputable section

namespace CatLib.Ising

/-- The labels `0, 1, 2` stand for `𝟙, ψ, σ` respectively. -/
abbrev Label := Fin 3

/-- Multiplicity-free fusion. The fermion has order two, fixes the spin
object, and the square of the spin object is the sum of the two even lines. -/
def fusion (a b c : Label) : Bool :=
  if a = 0 then b == c else if b = 0 then a == c else if a = b then
    if a = 1 then c == 0 else c != 2
  else c == 2

/-- The fermion `ψ` has order two. -/
theorem fermion_squared (c : Label) : fusion 1 1 c = decide (c = 0) := by decide +revert

/-- Tensoring the fermion with the spin object returns the spin object. -/
theorem fermion_spin (c : Label) : fusion 1 2 c = decide (c = 2) := by decide +revert

/-- The spin square has precisely the unit and the fermion as summands. -/
theorem spin_squared (c : Label) : fusion 2 2 c = decide (c = 0 ∨ c = 1) := by decide +revert

/-- The positive-angle sixteenth root `exp(πi/8)`, the twist of the spin object. -/
def ζ : ℂ := Complex.exp (Real.pi / 8 * Complex.I)

theorem ζ_pow_eight : ζ ^ 8 = -1 := by
  rw [ζ, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem ζ_pow_sixteen : ζ ^ 16 = 1 := by
  rw [show (16 : ℕ) = 8 + 8 from rfl, pow_add, ζ_pow_eight]
  norm_num

/-- The Hadamard coefficient `1/√2 = (ζ² + ζ⁻²)/2`. -/
def hadamard : ℂ := (ζ ^ 2 - ζ ^ 6) / 2

theorem hadamard_sq : hadamard ^ 2 = 1 / 2 := by
  unfold hadamard
  linear_combination (ζ ^ 4 / 4 - 1 / 2) * ζ_pow_eight

/-- A nonzero symbol is a power of the Hadamard coefficient times a phase.
Absence of a channel is represented by `none`. -/
abbrev Amplitude := Option (ℕ × ℕ)

/-- Interpret an amplitude as a complex number. -/
def value : Amplitude → ℂ
  | none => 0
  | some (d, j) => hadamard ^ d * ζ ^ j

private def times : Amplitude → Amplitude → Amplitude
  | some (d,j), some (e,k) => some (d + e, (j + k) % 16)
  | _, _ => none

theorem phase_mod (j : ℕ) : ζ ^ (j % 16) = ζ ^ j := by
  calc
    ζ ^ (j % 16) = ζ ^ (j % 16) * (ζ ^ 16) ^ (j / 16) := by simp [ζ_pow_sixteen]
    _ = ζ ^ j := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem value_times (a b : Amplitude) : value (times a b) = value a * value b := by
  rcases a with _ | ⟨d,j⟩ <;> rcases b with _ | ⟨e,k⟩ <;>
    simp [times, value, phase_mod, pow_add]
  ring

/-- The sparse Ising associator before interpretation in ℂ. -/
def fSymbol (a b c d x y : Label) : Amplitude :=
  if fusion a b x && fusion x c d && fusion b c y && fusion a y d then
    if a = 2 ∧ b = 2 ∧ c = 2 then some (1, if x = 1 ∧ y = 1 then 8 else 0)
    else if (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1)
      then some (0,8) else some (0,0)
  else none

/-- The exponent of the exchange phase on an admissible Ising fusion channel. -/
def exchangeExponent (a b c : Label) : ℕ :=
  if a = 0 ∨ b = 0 then 0 else
    if a = 1 ∧ b = 1 then 8 else if a ≠ b then 12 else if c = 0 then 15 else 3

/-- The sparse Ising braiding before interpretation in ℂ. -/
def rSymbol (a b c : Label) : Amplitude :=
  if fusion a b c then some (0, exchangeExponent a b c) else none

/-- The matrix entry of `(a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)` in output `d`, going
from the left channel `x` to the right channel `y`. -/
def associator (a b c d x y : Label) : ℂ := value (fSymbol a b c d x y)

/-- The scalar on the degree-`c` component of the braiding of `a` and `b`. -/
def braiding (a b c : Label) : ℂ := value (rSymbol a b c)

/-- The nonzero summands in a coherence equation either coincide term by term
or use one of four identities for the Hadamard matrix and the sixteenth roots. -/
private def ChannelSum (a b c t : Amplitude) : Prop :=
  (b = none ∧ c = none ∧ a = t) ∨ (a = none ∧ c = none ∧ b = t) ∨
  (a = none ∧ b = none ∧ c = t) ∨
  (a = some (2,0) ∧ b = some (2,0) ∧ c = none ∧ t = some (0,0)) ∨
  (a = some (2,0) ∧ b = some (2,8) ∧ c = none ∧ t = none) ∨
  (a = some (2,0) ∧ b = some (2,4) ∧ c = none ∧ t = some (1,2)) ∨
  (a = some (2,0) ∧ b = some (2,12) ∧ c = none ∧ t = some (1,14))

private instance (a b c t : Amplitude) : Decidable (ChannelSum a b c t) := by
  unfold ChannelSum
  infer_instance

private theorem ChannelSum.sound {a b c t : Amplitude} (h : ChannelSum a b c t) :
    value a + value b + value c = value t := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    simp [value, hadamard_sq, ζ_pow_eight]
  · norm_num
  · unfold hadamard
    linear_combination ζ_pow_eight / 2
  · unfold hadamard
    linear_combination ((ζ ^ 12 - ζ ^ 8 + 1) / 2) * ζ_pow_eight

private def triple (a b c : Amplitude) : Amplitude := times (times a b) c

private theorem value_triple (a b c : Amplitude) :
    value (triple a b c) = value a * value b * value c := by simp [triple, value_times]

private abbrev threeChannels (f : Label → Amplitude) (t : Amplitude) : Prop :=
  ChannelSum (f 0) (f 1) (f 2) t

private theorem sum_sound {f : Label → Amplitude} {t : Amplitude} (h : threeChannels f t) :
    ∑ i, value (f i) = value t := by
  simpa [Fin.sum_univ_succ, add_assoc] using ChannelSum.sound h

/-- The five changes of bracketing of a fourfold Ising tensor product satisfy the pentagon. -/
theorem pentagon (a b c d e p x z t : Label) :
    ∑ y, associator a b c p x y * associator a y d e p t * associator b c d t y z =
      associator x c d e p z * associator a b z e x t := by
  let term (y : Label) := triple (fSymbol a b c p x y) (fSymbol a y d e p t) (fSymbol b c d t y z)
  let target := times (fSymbol x c d e p z) (fSymbol a b z e x t)
  have check : threeChannels term target := by
    dsimp only [term, target]
    decide +revert
  simpa only [term, target, associator, value_triple, value_times] using sum_sound check

/-- The forward hexagon for exchanging a simple with the tensor product of two simples. -/
theorem hexagon (a b c d x y : Label) :
    ∑ z, associator a b c d x z * braiding a z d * associator b c a d z y =
      braiding a b x * associator b a c d x y * braiding a c y := by
  let term (z : Label) := triple (fSymbol a b c d x z) (rSymbol a z d) (fSymbol b c a d z y)
  let target := triple (rSymbol a b x) (fSymbol b a c d x y) (rSymbol a c y)
  have check : threeChannels term target := by
    dsimp only [term, target]
    decide +revert
  simpa only [term, target, associator, braiding, value_triple] using sum_sound check

/-- The reverse hexagon; the inverse associator matrix is its transpose in this gauge. -/
theorem hexagon_reverse (a b c d x y : Label) :
    ∑ z, associator a b c d z x * braiding z c d * associator c a b d y z =
      braiding b c x * associator a c b d y x * braiding a c y := by
  let term (z : Label) := triple (fSymbol a b c d z x) (rSymbol z c d) (fSymbol c a b d y z)
  let target := triple (rSymbol b c x) (fSymbol a c b d y x) (rSymbol a c y)
  have check : threeChannels term target := by
    dsimp only [term, target]
    decide +revert
  simpa only [term, target, associator, braiding, value_triple] using sum_sound check

private def diagonal (valid : Bool) : Amplitude := if valid then some (0, 0) else none

private theorem value_diagonal (valid : Bool) : value (diagonal valid) = if valid then 1 else 0 := by
  cases valid <;> simp [diagonal, value]

/-- The associator rows form an orthonormal basis on the allowed left fusion paths. -/
theorem orthogonal_rows (a b c d x y : Label) :
    ∑ z, associator a b c d x z * associator a b c d y z =
      if x = y ∧ fusion a b x ∧ fusion x c d then 1 else 0 := by
  let term (z : Label) := times (fSymbol a b c d x z) (fSymbol a b c d y z)
  let target := diagonal (x == y && fusion a b x && fusion x c d)
  have check : threeChannels term target := by
    dsimp only [term, target]
    decide +revert
  simpa only [term, target, value_times, value_diagonal, associator, Bool.and_eq_true,
    beq_iff_eq, and_assoc] using sum_sound check

/-- The associator columns are orthonormal on the allowed right fusion paths. -/
theorem orthogonal_columns (a b c d x y : Label) :
    ∑ z, associator a b c d z x * associator a b c d z y =
      if x = y ∧ fusion b c x ∧ fusion a x d then 1 else 0 := by
  let term (z : Label) := times (fSymbol a b c d z x) (fSymbol a b c d z y)
  let target := diagonal (x == y && fusion b c x && fusion a x d)
  have check : threeChannels term target := by
    dsimp only [term, target]
    decide +revert
  simpa only [term, target, value_times, value_diagonal, associator, Bool.and_eq_true,
    beq_iff_eq, and_assoc] using sum_sound check

/-- A forbidden fusion path contributes no associator coefficient. -/
theorem associator_supported (a b c d x y : Label) (h : associator a b c d x y ≠ 0) :
    (fusion a b x && fusion x c d && fusion b c y && fusion a y d) = true := by
  by_contra h'
  exact h (by simp [associator, fSymbol, h', value])

/-- The associator with a unit in the middle acts as the identity. -/
theorem triangle (a b d : Label) (h : fusion a b d) : associator a 0 b d a b = 1 := by
  have all : ∀ a b d : Label, fusion a b d → fSymbol a 0 b d a b = some (0,0) := by decide
  simp [associator, all a b d h, value]

theorem hadamard_ne_zero : hadamard ≠ 0 := by
  intro h
  simpa [h] using hadamard_sq

/-- The vacuum-to-vacuum coefficient used by the duality of each line. -/
theorem vacuumEntry (a : Label) :
    associator a a a a 0 0 = if a = 2 then hadamard else 1 := by
  have h : fSymbol a a a a 0 0 = some (if a = 2 then 1 else 0, 0) := by decide +revert
  unfold associator
  rw [h]
  by_cases ha : a = 2 <;> simp [ha, value]

/-- Every simple Ising label is self-dual. -/
theorem selfDual (a b : Label) : fusion a b 0 = decide (a = b) := by decide +revert

theorem braiding_supported (a b c : Label) : braiding a b c ≠ 0 ↔ fusion a b c := by
  by_cases h : fusion a b c
  · simp only [braiding, rSymbol, h, ite_true, value, pow_zero, one_mul, iff_true]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  · simp [braiding, rSymbol, h, value]

end CatLib.Ising

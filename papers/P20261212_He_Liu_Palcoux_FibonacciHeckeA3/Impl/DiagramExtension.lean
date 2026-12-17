/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors
public import CatLib.FusionCategory.Dimension.GoldenRatio

/-! # The four-row obstruction to a fixed point in Theorem 7.2

The labels in [the HS4 data](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/blob/06791ddc0b73d60a93c07a86489a0de0fbd4b919/certificates/h4_rank_bound.json)
are one-based. The corresponding Lean indices range from 0 to 73.
Only the rational parts of rows 9, 10, 45 and 47 on twist-one columns
are used. The two twist conventions share one proof.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Diagram
open scoped goldenRatio
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def vacuum : Fin 74 → ℤ × ℤ :=
  ![(12,0),(15,0),(12,0),(6,-2),(6,2),(12,0),(6,0),(6,0),(9,-4),(9,4),(14,-6),(14,6),(6,2),(6,-2),(3,0),(10,0),(-6,6),(-6,6),(6,6),(6,6),(-6,6),(-6,6),(6,6),(6,6),(15,0),(12,0),(6,0),(6,0),(9,-4),(9,4),(14,-6),(14,6),(3,0),(10,0),(-6,6),(-6,6),(6,6),(6,6),(-6,6),(-6,6),(6,6),(6,6),(30,0),(30,0),(20,0),(20,0),(20,0),(20,0),(-6,6),(-6,6),(6,6),(6,6),(-6,6),(-6,6),(6,6),(6,6),(0,4),(0,4),(0,4),(0,4),(6,-2),(6,-2),(6,2),(6,2),(0,8),(0,8),(0,8),(0,8),(6,2),(6,2),(6,-2),(6,-2),(2,0),(2,0)]

def sign : Fin 74 → ℤ × ℤ :=
  ![(12,0),(15,0),(-12,0),(6,-2),(6,2),(12,0),(-6,0),(-6,0),(9,-4),(9,4),(-14,6),(-14,-6),(6,2),(6,-2),(3,0),(-10,0),(-6,6),(-6,6),(6,6),(6,6),(6,-6),(6,-6),(-6,-6),(-6,-6),(15,0),(-12,0),(-6,0),(-6,0),(9,-4),(9,4),(-14,6),(-14,-6),(3,0),(-10,0),(-6,6),(-6,6),(6,6),(6,6),(6,-6),(6,-6),(-6,-6),(-6,-6),(30,0),(30,0),(-20,0),(-20,0),(-20,0),(-20,0),(6,-6),(6,-6),(-6,-6),(-6,-6),(6,-6),(6,-6),(-6,-6),(-6,-6),(0,4),(0,4),(0,4),(0,4),(6,-2),(6,-2),(6,2),(6,2),(0,8),(0,8),(0,8),(0,8),(6,2),(6,2),(6,-2),(6,-2),(-2,0),(-2,0)]

def exponent : Fin 74 → ℕ :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,24,36,24,36,24,36,24,0,30,30,30,0,0,30,30,0,30,36,24,36,24,6,54,6,54,15,45,20,40,10,50,48,12,48,12,18,42,18,42,20,40,20,40,48,12,48,12,8,52,32,28,48,12,48,12,30,0]

/-- In the twisted extension the odd labels acquire a factor of i. -/
def phase (twisted : Bool) (j : Fin 74) : ℕ :=
  exponent j + if twisted = true ∧ vacuum j ≠ sign j then 15 else 0

/-- The phase change produces no new twist-one columns. -/
theorem support : ∀ (b : Bool) (j : Fin 74), 60 ∣ phase b j →
    exponent j = 0 ∧ (b = true → vacuum j = sign j) := by decide +kernel

def row : Fin 4 → Fin 74 := ![8,9,44,46]

/-- Rational part of 120 S on the indicated columns, extended by zero. -/
def rational : Fin 4 → Fin 74 → ℤ :=
  ![![12,15,12,6,6,12,6,6,9,9,14,14,6,6,3,10,0,0,0,0,0,0,0,0,15,0,0,0,9,9,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
    ![12,15,12,6,6,12,6,6,9,9,14,14,6,6,3,10,0,0,0,0,0,0,0,0,15,0,0,0,9,9,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],
    ![0,0,0,20,20,0,0,0,20,20,-20,-20,-20,-20,0,20,0,0,0,0,0,0,0,0,0,0,0,0,-20,-20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20],
    ![0,0,0,20,20,0,0,0,20,20,20,20,-20,-20,0,-20,0,0,0,0,0,0,0,0,0,0,0,0,-20,-20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20]]

/-- The five vacuum weights of §7.2 select ten labels. -/
def regular (j : Fin 74) : ℕ :=
  if exponent j ≠ 0 then 0 else
  if vacuum j = (9,-4) ∨ vacuum j = (9,4) then 1 else
  if vacuum j = (3,0) then 2 else
  if vacuum j = (6,-2) ∨ vacuum j = (6,2) then 3 else 0

theorem regular_entries : ∀ j, regular j =
    ![0,0,0,3,3,0,0,0,1,1,0,0,3,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] j := by
  decide +kernel

def R (i : Fin 4) (j : Fin 74) : ℤ := rational i j - if row i = j then 120 else 0

/-- The nonnegative remainder in §7.2, indexed from zero. -/
def remainder (j : Fin 74) : ℕ :=
  if j = 3 ∨ j = 4 then 4 else if j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 32 then 2 else 0

/-- The four-row identity with denominators cleared. -/
theorem four_rows : ∀ j, exponent j = 0 →
    120 * (regular j : ℤ) = (if j = 8 then 480 else 0) +
      2 * (R 0 j - R 1 j) - 3 * (R 2 j + R 3 j) + 120 * remainder j := by decide +kernel

private theorem irrational_part (a b : ℤ) (eq : (a : ℂ) + b * (Real.sqrt 5 : ℂ) = 0) :
    a = 0 := by
  have h : (a : ℝ) + b * Real.sqrt 5 = 0 := by exact_mod_cast eq
  have e : Real.sqrt 5 = 2 * φ - 1 := by unfold Real.goldenRatio; ring
  rw [e] at h
  have q := GoldenRatio.coeff (a := a-b) (b := 2*b) (c := 0) (d := 0) (by push_cast; linarith)
  omega

variable {v : Fin 74 → ℕ}

private theorem row_annihilates (twisted : Bool) (S : Fin 74 → ℂ) (i : Fin 4)
    (coeff : ∃ b : Fin 74 → ℤ, ∀ j, phase twisted j = 0 →
      120 * S j = (rational i j : ℂ) + b j * (Real.sqrt 5 : ℂ))
    (supp : ∀ j, phase twisted j ≠ 0 → v j = 0)
    (fixed : ∑ j, S j * v j = (v (row i) : ℂ)) :
    ∑ j, R i j * (v j : ℤ) = 0 := by
  obtain ⟨b,hb⟩ := coeff
  apply irrational_part _ (∑ j, b j * (v j : ℤ))
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  have step (j : Fin 74) :
      (R i j : ℂ) * v j + (b j : ℂ) * v j * Real.sqrt 5 =
        120 * (S j * v j) - if row i = j then 120 * (v j : ℂ) else 0 := by
    by_cases hj : phase twisted j = 0
    · rw [← mul_assoc, hb j hj]
      by_cases hij : row i = j <;> simp only [R, hij, ite_true, ite_false, Int.cast_sub,
        Int.cast_ofNat, Int.cast_zero] <;> ring
    · simp [supp j hj]
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, fixed]
  simp

/-- Either extension has overlap at least four with every normalized
nonnegative fixed vector. Only four equations of S are needed. -/
theorem rank_bound (twisted : Bool) {z : ℂ} (prim : IsPrimitiveRoot z 60)
    (S : Fin 74 → Fin 74 → ℂ)
    (coeff : ∀ i, ∃ b : Fin 74 → ℤ, ∀ j, phase twisted j = 0 →
      120 * S (row i) j = (rational i j : ℂ) + b j * (Real.sqrt 5 : ℂ))
    (unit : v 8 = 1) (s : ∀ i, ∑ j, S i j * v j = (v i : ℂ))
    (t : ∀ j, z ^ phase twisted j * (v j : ℂ) = v j) :
    4 ≤ ∑ j, regular j * v j := by
  have vanish (j) (hj : phase twisted j ≠ 0) : v j = 0 := by
    by_contra ne
    have one := mul_right_cancel₀ (show (v j : ℂ) ≠ 0 by exact_mod_cast ne)
      ((t j).trans (one_mul _).symm)
    obtain ⟨old,even⟩ := support twisted j ((prim.pow_eq_one_iff_dvd _).mp one)
    apply hj
    simp [phase, old]
    exact even
  have supp (j) (hj : exponent j ≠ 0) : v j = 0 :=
    vanish j (by unfold phase; split <;> omega)
  have null (i) : ∑ j, R i j * (v j : ℤ) = 0 :=
    row_annihilates twisted (S (row i)) i (coeff i) vanish (s _)
  have le : ∑ j : Fin 74, (((if j = 8 then 480 else 0) +
        2 * (R 0 j - R 1 j) - 3 * (R 2 j + R 3 j)) * (v j : ℤ)) ≤
      ∑ j, 120 * ((regular j : ℤ) * v j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases eq : exponent j = 0
    · rw [← mul_assoc]
      rw [four_rows j eq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · simp [supp j eq]
  simp only [sub_mul, add_mul, ite_mul, zero_mul, mul_assoc, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, null, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, unit] at le
  have h : (4 : ℤ) ≤ ∑ j, (regular j : ℤ) * v j := by omega
  exact_mod_cast h

/-- On the order-two group a normalized scalar associativity defect is
either trivial or the sign on three odd entries. The cocycle equation on
four odd entries determines the only scalar left by normalization. -/
theorem two_cocycles (w : Bool → Bool → Bool → ℂ)
    (unit : ∀ a b c, a = false ∨ b = false ∨ c = false → w a b c = 1)
    (pent : ∀ a b c d, w b c d * w a (b ^^ c) d * w a b c =
      w (a ^^ b) c d * w a b (c ^^ d)) :
    (∀ a b c, w a b c = 1) ∨
      (∀ a b c, w a b c = if a && b && c then -1 else 1) := by
  have sq : w true true true ^ 2 = (1 : ℂ)^2 := by
    simpa [unit, sq] using pent true true true true
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
  · left
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [h, unit]
  · right
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [h, unit]

end CatLib.MoritaClassification.Diagram

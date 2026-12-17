/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:02:44 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.FiniteDifferences
public import CatLib.RepresentationTheory.OrientedBrauer.MatchingWeights
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-! # Growth of stable matching weights

After dividing out the number of internal matchings, the total weight
on a balanced row has vanishing high differences. The induction is on
the number of vertices in the fixed suffix. A strand that reaches this
suffix removes one of its vertices.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Number of matchings of an uncolored row of length 2n. -/
def pairCount : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1) * pairCount n

theorem pairCount_pos (n : ℕ) : 0 < pairCount n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- Balanced test row in the oriented or unoriented presentation. -/
def balanced (d : Bool → Bool) (n : ℕ) : List Bool :=
  if d true then List.replicate (2*n) true else Weight.mixed n n

def matchingCount (d : Bool → Bool) (n : ℕ) : ℕ :=
  if d true then pairCount n else n.factorial

theorem matchingCount_pos (d : Bool → Bool) (n : ℕ) : 0 < matchingCount d n := by
  unfold matchingCount
  split
  · exact pairCount_pos _
  · exact Nat.factorial_pos _

variable {k : Type*} [Field k] [CharZero k] {d : Bool → Bool} {S : List Bool}

namespace Weight

def oriented (w : Weight k d S) (r n : ℕ) :=
  total w (mixed n (n+r)) / ((n+r).factorial : k)

theorem polynomial_oriented {S : List Bool} (hx : d true = false) (w : Weight k d S) (h : Stable w)
    (r : ℕ) : PolynomialSequence (oriented w r) := by
  apply PolynomialSequence.of_difference
  have eq : fwdDiff 1 (oriented w r) = fun n =>
      ∑ q : Pick (d true) S, oriented (through w true q.2) (r+1) n := by
    funext n
    unfold fwdDiff oriented
    rw [show n+1+r = n+r+1 by omega, show n+(r+1) = n+r+1 by omega,
      total_mixed w h hx, ← Finset.sum_div, Nat.factorial_succ, Nat.cast_mul]
    have z : ((n+r+1:ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [add_div, mul_div_mul_left _ _ z, add_sub_cancel_left]
  rw [eq]
  apply PolynomialSequence.sum
  intro q
  exact polynomial_oriented hx (through w true q.2) (h.through true q.2) _
termination_by S.length
decreasing_by rw [q.2.length]; exact Nat.lt_succ_self _

def evenRow (w : Weight k d S) (n : ℕ) :=
  total w (List.replicate (2*n) true) / (pairCount n : k)

def oddRow (w : Weight k d S) (n : ℕ) :=
  total w (List.replicate (2*n+1) true) / (pairCount (n+1) : k)

theorem difference_even (hx : d true = true) (w : Weight k d S) (h : Stable w) :
    fwdDiff 1 (evenRow w) = fun n =>
      ∑ q : Pick (d true) S, oddRow (through w true q.2) n := by
  funext n
  unfold fwdDiff evenRow oddRow
  rw [show 2*(n+1) = 2*n+2 by omega, total_mono w h hx, ← Finset.sum_div,
    pairCount, Nat.cast_mul]
  have z : ((2*n+1:ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [add_div, mul_div_mul_left _ _ z, add_sub_cancel_left]

theorem step_odd (hx : d true = true) (w : Weight k d S) (h : Stable w) :
    PolynomialSequence.oddStep 0 (oddRow w) = fun n =>
      ∑ q : Pick (d true) S, evenRow (through w true q.2) n := by
  funext n
  unfold PolynomialSequence.oddStep oddRow evenRow
  rw [← Finset.sum_div]
  have z : ((2*n+1:ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [pairCount, Nat.cast_mul, Nat.cast_zero, mul_zero, zero_add,
    show 2*(n:k)+1 = ((2*n+1:ℕ):k) by simp, ← mul_div_assoc,
    mul_div_mul_left _ _ z]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    erw [total_cons w h true [], Pick.sum_nil, zero_add]
    rfl
  | succ n =>
    rw [Nat.succ_sub_one, show 2*(n+1)+1 = (2*n+1)+2 by omega, total_mono w h hx,
      show 2*(n+1) = (2*n+1)+1 by omega, add_div]
    push_cast
    ring

theorem polynomial_unoriented {S : List Bool} (hx : d true = true) (w : Weight k d S) (h : Stable w) :
    PolynomialSequence (evenRow w) ∧ PolynomialSequence (oddRow w) := by
  constructor
  · apply PolynomialSequence.of_difference
    rw [difference_even hx w h]
    apply PolynomialSequence.sum
    intro q
    exact (polynomial_unoriented hx (through w true q.2) (h.through true q.2)).2
  · apply PolynomialSequence.of_oddStep
    rw [step_odd hx w h]
    apply PolynomialSequence.sum
    intro q
    exact (polynomial_unoriented hx (through w true q.2) (h.through true q.2)).1
termination_by S.length
decreasing_by all_goals rw [q.2.length]; exact Nat.lt_succ_self _

theorem polynomial_total (w : Weight k d S) (h : Stable w) :
    PolynomialSequence (fun n => total w (balanced d n) / (matchingCount d n : k)) := by
  cases e : d true with
  | false =>
    simp only [balanced,matchingCount,e,Bool.false_eq_true,ite_false]
    exact polynomial_oriented e w h 0
  | true =>
    simp only [balanced,matchingCount,e,ite_true]
    exact (polynomial_unoriented e w h).1

end Weight
end CatLib.OrientedBrauer

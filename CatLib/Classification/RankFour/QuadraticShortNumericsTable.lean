/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:45:39 +08:00
-/
module

public import Mathlib.Tactic

/-! # Rational bounds for a short complementary quadratic pair

The roots of the unit quotient have sum `z` and product `k`. The
integer square root places their larger root in an interval of length
1/200. Each admissible short pair is tested against the lower bound
for the sum of ordinary and signed reciprocal-square moments.
-/
@[expose] public section
namespace CatLib.RankFour.QuadraticShort

/-- Lower endpoint for the larger root of `X²-zX+k`. -/
def rootLower (k z : ℕ) : ℚ :=
  ((100*z + Nat.sqrt (10000*(z^2-4*k)) : ℕ) : ℚ)/200

/-- Lower bound for U+V−1 when `y ≤ 1/e`, `a ≤ u ≤ b` and
`u(1/e+1/E)` bounds the ordinary mass from above. -/
def score {F : Type*} [Field F] [LinearOrder F] (L T q a b y : F) : F :=
  (a*y)^2 + (max 0 (1-b*q))^2/2 + y^2 + (T/L)^2 - 2/L - 1

def Box (L T k z : ℕ) : Prop :=
  let a := rootLower k z
  let b := a+1/200
  let q := 1-(T:ℚ)/L
  let x := b/(1000*k)
  let y := q-x
  let H := score (L:ℚ) T q a b y
  0 < y ∧ 0 < H-x ∧ 3*x < (H-x)^2

private instance (L T k z : ℕ) : Decidable (Box L T k z) := by unfold Box; infer_instance

def Short (L T : ℕ) : Prop := 0<T ∧ T<L ∧ 4*L<T^2 ∧ L∣T^2 ∧ ¬IsSquare (T^2-4*L)
private instance (L T : ℕ) : Decidable (Short L T) := by unfold Short; infer_instance

def Compatible (L T k z : ℕ) : Prop := 1≤k ∧ k+2≤z ∧
  IsSquare ((T^2-4*L)*(z^2-4*k)) ∧ (k=1 → z=3 → 5∣T)
private instance (L T k z : ℕ) : Decidable (Compatible L T k z) := by unfold Compatible; infer_instance

private def check : Bool :=
  (List.range 100).all fun L => (List.range L).all fun T =>
    if Short L T then
      decide (10*(L-T)>L) && ((List.range 20).all fun k =>
        (List.range 21).all fun z => if Compatible L T k z then decide (Box L T k z) else true)
    else true

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certificate : check = true := by decide +kernel

/-- Every short pair has complementary inverse mass greater than one tenth.
The second conclusion gives the strict moment inequality at every compatible
pair of trace and norm parameters in range. -/
theorem checked {L T : ℕ} (short : Short L T) (bound : L<100) :
    10*(L-T)>L ∧ ∀ k<20, ∀ z<21, Compatible L T k z → Box L T k z := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp certificate L
    (List.mem_range.mpr bound)) T (List.mem_range.mpr short.2.1)
  rw [ite_eq_left short] at h
  obtain ⟨ltl,boxes⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true ltl,?_⟩
  intro k hk z hz valid
  have row := List.all_eq_true.mp (List.all_eq_true.mp boxes k (List.mem_range.mpr hk)) z
    (List.mem_range.mpr hz)
  simpa only [ite_eq_left valid,decide_eq_true_eq] using row

end CatLib.RankFour.QuadraticShort

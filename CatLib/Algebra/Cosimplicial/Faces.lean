/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:18:03 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Units
public import CatLib.CategoryTheory.Monoidal.Twisting.Gauge

/-! # Ordered face products for cosimplicial groups

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §4.
The equation and relation are written in the order displayed in the paper.
For noncommutative groups, changing only one of the two orders matters.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (A : CosimplicialObject GrpCat.{u}) {n : ℕ}

/-- Even face indices in increasing order. -/
def evens (n : ℕ) := (List.finRange (n+2)).filter (fun i => i.val % 2 == 0)

/-- Odd face indices in decreasing order. -/
def odds (n : ℕ) := ((List.finRange (n+2)).filter (fun i => i.val % 2 == 1)).reverse

/-- The ordered product of faces. -/
def product (is : List (Fin (n+2))) (a : A.obj ⦋n⦌) : A.obj ⦋n+1⦌ :=
  (is.map fun i => A.δ i a).prod

/-- The cocycle equation. -/
def Cycle (a : A.obj ⦋n⦌) : Prop := product A (evens n) a = product A (odds n) a

/-- The relation displayed before Proposition 2. -/
def Related (a b : A.obj ⦋n+1⦌) : Prop :=
  ∃ c : A.obj ⦋n⦌, a * product A (evens n) c = product A (odds n) c * b

@[simp] theorem product_one (is : List (Fin (n+2))) : product A is 1 = 1 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change A.δ i 1 * product A is 1 = _
    rw [ih, map_one, one_mul]

theorem cycle_one (n : ℕ) : Cycle A (1 : A.obj ⦋n⦌) := by simp [Cycle]

theorem cycle_one_iff (a : A.obj ⦋1⦌) :
    Cycle A a ↔ A.δ 0 a * A.δ 2 a = A.δ 1 a := by
  change A.δ (n := 1) 0 a * (A.δ 2 a * 1) = A.δ 1 a * 1 ↔ _
  simp only [mul_one]

theorem cycle_two_iff (a : A.obj ⦋2⦌) :
    Cycle A a ↔ A.δ 0 a * A.δ 2 a = A.δ 3 a * A.δ 1 a := by
  change A.δ (n := 2) 0 a * (A.δ 2 a * 1) = A.δ 3 a * (A.δ 1 a * 1) ↔ _
  simp only [mul_one]

theorem cycle_three_iff (a : A.obj ⦋3⦌) :
    Cycle A a ↔ A.δ 0 a * A.δ 2 a * A.δ 4 a = A.δ 3 a * A.δ 1 a := by
  change A.δ (n := 3) 0 a * (A.δ 2 a * (A.δ 4 a * 1)) = A.δ 3 a * (A.δ 1 a * 1) ↔ _
  simp only [mul_one, mul_assoc]

theorem related_two_iff (a b : A.obj ⦋2⦌) :
    Related A a b ↔ ∃ c : A.obj ⦋1⦌, a * (A.δ 0 c * A.δ 2 c) = A.δ 1 c * b := by
  refine exists_congr fun c => ?_
  change a * (A.δ (n := 1) 0 c * (A.δ 2 c * 1)) = A.δ 1 c * 1 * b ↔ _
  simp only [mul_one]

theorem related_three_iff (a b : A.obj ⦋3⦌) :
    Related A a b ↔ ∃ c : A.obj ⦋2⦌,
      a * (A.δ 0 c * A.δ 2 c) = (A.δ 3 c * A.δ 1 c) * b := by
  refine exists_congr fun c => ?_
  change a * (A.δ (n := 2) 0 c * (A.δ 2 c * 1)) = A.δ 3 c * (A.δ 1 c * 1) * b ↔ _
  simp only [mul_one]

end CatLib.Cosimplicial

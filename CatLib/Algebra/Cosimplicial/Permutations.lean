/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:40:12 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Crossing

/-! # Testing the two gauge orders on permutations

Attach the swaps of 0 with 1 and 1 with 2 to the two marks. Evaluate
the putative coboundary on the identity simplex, then on the letter 0.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace Marked

variable {S T : SimplexCategory} {G : Type*} [Group G]

lemma full (x : S ⟶ T) : Contains x x := ⟨𝟙 _, Category.id_comp _⟩

/-- A gauge supported at just two maps. -/
def probe (x y : S ⟶ T) (p q : G) : labels x y p q S where
  val z := if z = x then p else if z = y then q else 1
  property z := by
    dsimp only
    split
    · subst z
      exact ⟨fun h => (h (full x)).elim, fun _ => Subgroup.mem_zpowers p,
        fun h => (h (full x)).elim⟩
    · split
      · subst z
        exact ⟨fun _ => Subgroup.mem_zpowers q, fun h => (h (full y)).elim,
          fun _ h => (h (full y)).elim⟩
      · exact ⟨fun _ => Subgroup.one_mem _, fun _ => Subgroup.one_mem _, fun _ _ => rfl⟩

abbrev p : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev q : Equiv.Perm (Fin 3) := Equiv.swap 1 2
abbrev A (n : ℕ) := group (first n) (second n) p q

def changeOfGauge (n : ℕ) : (A n).obj ⦋n⦌ := probe (first n) (second n) p q

def image (n : ℕ) : (A n).obj ⦋n+1⦌ :=
  (product (A n) (odds n) (changeOfGauge n))⁻¹ * product (A n) (evens n) (changeOfGauge n)

theorem related (n : ℕ) : Related (A n) 1 (image n) :=
  ⟨changeOfGauge n, by rw [one_mul, image, mul_inv_cancel_left]⟩

def test (n : ℕ) (is : List (Fin (n+3))) : Fin 3 :=
  (product (A n) is (image n)).val (𝟙 _) 0

theorem fail (n : ℕ) (h : test n (evens (n+1)) ≠ test n (odds (n+1))) :
    ¬Cycle (A n) (image n) :=
  fun e => h (congrArg (fun a : (A n).obj ⦋n+2⦌ => a.val (𝟙 _) 0) e)

theorem fail_zero : ¬Cycle (A 0) (image 0) := fail 0 (by decide)
theorem fail_one : ¬Cycle (A 1) (image 1) := fail 1 (by decide)
theorem fail_two : ¬Cycle (A 2) (image 2) := fail 2 (by decide)

end Marked

end CatLib.Cosimplicial

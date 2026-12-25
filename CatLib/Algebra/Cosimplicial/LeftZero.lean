/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:18:46 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Faces
public import CatLib.Algebra.Cosimplicial.Words
public import Mathlib.Tactic.Abel

/-! # A gauge arising from a square-zero difference in a monoid algebra

The monoid has an identity and two left zeros. The difference of the two
basis elements squares to zero, so one plus this difference is a unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace Obstruction
open Words MonoidAlgebra

/-- The three-element monoid. -/
inductive L
  | e | a | b
  deriving DecidableEq

open L

instance : Monoid L where
  one := e
  mul x y := match x with
    | e => y
    | a => a
    | b => b
  one_mul y := rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> rfl

/-- A letter acts only at the unique interior cut. -/
def letter : L →* labels L ⦋1⦌ where
  toFun x := ⟨fun i => if i ⊥ = i ⊤ then 1 else x, by intro i h; simp [h]⟩
  map_one' := by
    apply Subtype.ext
    funext i
    exact ite_self _
  map_mul' x y := by
    apply Subtype.ext
    funext i
    change (if i ⊥ = i ⊤ then 1 else x * y) =
      (if i ⊥ = i ⊤ then 1 else x) * (if i ⊥ = i ⊤ then 1 else y)
    split <;> simp

/-- Davydov's algebra in this example. -/
abbrev E := algebra ℤ L
abbrev A := units E

/-- The nilpotent difference. -/
def difference : MonoidAlgebra ℤ (labels L ⦋1⦌) :=
  single (letter a) 1 - single (letter b) 1

theorem square_zero : difference * difference = 0 := by
  simp only [difference, sub_mul, mul_sub, single_mul_single, ← map_mul, one_mul]
  change _ - (single (letter a) (1 : ℤ) - single (letter b) 1) = _
  exact sub_self _

/-- The gauge in degree one. -/
def gauge : (MonoidAlgebra ℤ (labels L ⦋1⦌))ˣ where
  val := 1 + difference
  inv := 1 - difference
  val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, square_zero]; abel
  inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, square_zero]; abel

/-- The unique `b` prescribed by the printed relation with `a = 1` and this gauge. -/
def moved : A.obj ⦋2⦌ :=
  A.δ (n := 1) 1 gauge⁻¹ * (A.δ 0 gauge * A.δ 2 gauge)

theorem related : Related A 1 moved := by
  apply (related_two_iff A 1 moved).mpr
  exact ⟨gauge, by rw [one_mul, moved, map_inv, mul_inv_cancel_left]⟩

end Obstruction

end CatLib.Cosimplicial

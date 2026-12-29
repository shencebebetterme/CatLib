/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:44:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.WeylMatrix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases

/-! # Fundamental Clebsch–Gordan change of basis

In Vₙ₊₁ ⊗ V₁ use degree i for the weight n+2−2i. On the two-dimensional
weight spaces with basis xᵢ and yᵢ₋₁ the columns belonging to Vₙ₊₂ and Vₙ
are (1,qⁱ⁻ⁿ⁻²) and ([i],−qⁱ[n+2−i]). The determinant is −[n+2].
At degrees 0 and n+2 the second column vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumGroup
set_option backward.isDefEq.respectTransparency false

abbrev Pair (n : ℕ) := Fin (n+2) × Fin 2

variable {k : Type} [Field k] (q : kˣ) {n : ℕ}
local notation "Q" => quantumInteger k q
local notation "w" => weight q

def deg (i : Pair n) := i.1.val + i.2.val

theorem deg_le (i : Pair n) : deg i ≤ n+2 := by unfold deg; omega

def remaining (i : Pair n) : ℤ := n + 2 - (deg i : ℤ)

def top (i : Pair n) : k := if i.2 = 0 then 1 else w (-remaining i)

def bottom (i : Pair n) : k :=
  if i.2 = 0 then Q (deg i) else -(w (deg i) * Q (remaining i))

def topDual (i : Pair n) : k :=
  if i.2 = 0 then w (deg i) * Q (remaining i) else Q (deg i)

def bottomDual (i : Pair n) : k := if i.2 = 0 then w (-remaining i) else -1

theorem bottom_boundary (i : Pair n) (h : deg i = 0 ∨ deg i = n + 2) :
    bottom q i = 0 := by
  rcases i with ⟨i,j⟩
  fin_cases j
  · have e : deg (i,(0 : Fin 2)) = 0 := by simp [deg] at *; omega
    simp [bottom, e]
  · have e : remaining (i,(1 : Fin 2)) = 0 := by simp [deg,remaining] at *; omega
    simp [bottom, e]

/-- The inverse matrix identity on each weight space, before dividing. -/
theorem block_entry (i j : Pair n) (h : deg i = deg j) :
    top q i * topDual q j + bottom q i * bottomDual q j =
      if i = j then Q (n + 2) else 0 := by
  have e : w (-remaining j) * Q (deg j) + w (deg j) * Q (remaining j) = Q (n + 2) := by
    rw [← quantumInteger_add, show (deg j : ℤ) + remaining j = n + 2 by unfold remaining; ring]
  have r : remaining i = remaining j := by simp [remaining,h]
  by_cases hi : i.2 = j.2
  · have hij : i = j := Prod.ext (Fin.ext (by unfold deg at h; rw [hi] at h; omega)) hi
    subst i
    rw [ite_eq_left rfl, ← e]
    unfold top topDual bottom bottomDual
    split <;> ring
  · rw [ite_eq_right (fun a => hi (congrArg Prod.snd a))]
    simp only [top, topDual, bottom, bottomDual, h, r]
    split_ifs <;> first | omega | ring

variable (n)

/-- Inclusion of the summand of highest weight n+2. -/
def up : Matrix (Pair n) (Fin (n+3)) k :=
  Matrix.of fun i j => if deg i = j.val then top q i else 0

/-- Inclusion of the summand of highest weight n. -/
def down : Matrix (Pair n) (Fin (n+1)) k :=
  Matrix.of fun i j => if deg i = j.val+1 then bottom q i else 0

def upProj : Matrix (Fin (n+3)) (Pair n) k :=
  Matrix.of fun j i => if deg i = j.val then topDual q i / Q (n+2) else 0

def downProj : Matrix (Fin (n+1)) (Pair n) k :=
  Matrix.of fun j i => if deg i = j.val+1 then bottomDual q i / Q (n+2) else 0

theorem up_entry (i j : Pair n) :
    (up q n * upProj q n) i j =
      if deg j = deg i then top q i * topDual q j / Q (n+2) else 0 := by
  let a : Fin (n+3) := ⟨deg i, Nat.lt_succ_of_le (deg_le i)⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [up,upProj,of_apply,a,ite_true]
    split <;> simp [mul_div_assoc]
  · intro b _ h
    simp [up,show deg i ≠ b.val from fun e => h (Fin.ext e.symm)]

theorem down_entry (i j : Pair n) :
    (down q n * downProj q n) i j =
      if deg j = deg i then bottom q i * bottomDual q j / Q (n+2) else 0 := by
  by_cases hd : deg i = 0 ∨ deg i = n+2
  · simp [Matrix.mul_apply,down,bottom_boundary q i hd]
  have := deg_le i
  let a : Fin (n+1) := ⟨deg i-1,by omega⟩
  have ha : a.val + 1 = deg i := by dsimp [a]; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [down,downProj,of_apply,ha,ite_true]
    split <;> simp [mul_div_assoc]
  · intro b _ h
    simp [down,show deg i ≠ b.val+1 from fun e => h (Fin.ext (by omega))]

variable (hd : quantumInteger k q ((n : ℤ)+2) ≠ 0)
include hd

theorem total : up q n * upProj q n + down q n * downProj q n = 1 := by
  ext i j
  rw [Matrix.add_apply,up_entry,down_entry,Matrix.one_apply]
  by_cases h : deg j = deg i
  · rw [ite_eq_left h,ite_eq_left h, ← add_div,block_entry q i j h.symm]
    split <;> simp [hd]
  · simp [h, show i ≠ j from fun e => h (congrArg deg e.symm)]

theorem orthogonality :
    upProj q n * up q n = 1 ∧ upProj q n * down q n = 0 ∧
    downProj q n * up q n = 0 ∧ downProj q n * down q n = 1 := by
  have c : Fintype.card (Pair n) = Fintype.card (Fin (n+3) ⊕ Fin (n+1)) := by
    simp [Pair]; omega
  have e := (fromCols_mul_fromRows_eq_one_comm (Fintype.card_eq.mp c).some
    (up q n) (down q n) (upProj q n) (downProj q n)).mp (by
      rw [fromCols_mul_fromRows, total q n hd])
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at e
  exact e

end CatLib.QuantumSL2.Weyl

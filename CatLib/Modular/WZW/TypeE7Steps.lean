/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:22:54 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Letter
public import CatLib.Modular.WZW.CharacterOrbit

/-! # Two integer gradings on the E₇ minuscule orbit

The secondary grading is twice the sum of simple-root coordinates.
All twenty-eight chosen representatives increase that grading.
-/

@[expose] public section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {k l : ℕ}

theorem level_eq (a : Fin 7 → ℕ) :
    E₇.level a = 2*a 0 + 2*a 1 + 3*a 2 + 4*a 3 + 3*a 4 + 2*a 5 + a 6 := by
  simp [level,comark,rank,Fin.sum_univ_succ,add_assoc]

theorem eps_level (i : Fin 28) : E₇.signedLevel (eps i) = if i.val < 12 then 1 else 0 := by
  simp only [signedLevel,rank,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  revert i
  decide +kernel

theorem step_level_le (j : Bool × Fin 28) : E₇.signedLevel (step j) ≤ 1 := by
  rcases j with ⟨_ | _,j⟩ <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,map_neg] <;>
    rw [eps_level] <;> split <;> decide

def size (a : Weight .E₇ k) : ℕ :=
  34*a.val 0 + 49*a.val 1 + 66*a.val 2 + 96*a.val 3 + 75*a.val 4 + 52*a.val 5 + 27*a.val 6

def stepSize : Fin 28 → ℕ :=
  ![27,25,23,21,19,17,17,15,13,11,9,7,15,13,11,9,9,7,7,5,5,5,3,3,3,1,1,1]

theorem stepSize_eq : ∀ i, (stepSize i : ℤ) = 34*eps i 0 + 49*eps i 1 + 66*eps i 2 +
    96*eps i 3 + 75*eps i 4 + 52*eps i 5 + 27*eps i 6 := by decide +kernel

theorem size_eq_add (a : Weight .E₇ k) (x : Weight .E₇ l) (i : Fin 28)
    (h : x.degree = a.degree + eps i) : size x = size a + stepSize i := by
  have e (j : Fin 7) : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
  apply Nat.cast_injective (R := ℤ)
  unfold size
  push_cast
  rw [stepSize_eq,e,e,e,e,e,e,e]
  ring

theorem size_step (a : Weight .E₇ k) (x : Weight .E₇ l) (i : Fin 28)
    (h : x.degree = a.degree + eps i) : size a < size x := by
  rw [size_eq_add a x i h]
  exact Nat.lt_add_of_pos_right ((show ∀ i, 0 < stepSize i from by decide) i)

theorem level_eq_add (a : Weight .E₇ k) (x : Weight .E₇ l) (i : Fin 28)
    (h : x.degree = a.degree + eps i) :
    E₇.level x.val = E₇.level a.val + if i.val < 12 then 1 else 0 := by
  have e : (E₇.level x.val : ℤ) = E₇.level a.val + E₇.signedLevel (eps i) := by
    rw [← signedLevel_cast, ← signedLevel_cast, ← map_add]
    exact congrArg E₇.signedLevel h
  rw [eps_level] at e
  split_ifs at * <;> omega

theorem level_step (a : Weight .E₇ k) (x : Weight .E₇ l) (i : Fin 28)
    (h : x.degree = a.degree + eps i) :
    E₇.level x.val = E₇.level a.val ∨ E₇.level x.val = E₇.level a.val + 1 := by
  rw [level_eq_add a x i h]
  split <;> simp

end CatLib.WZW.TypeE7

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:53:22 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Letter
public import CatLib.Modular.WZW.CharacterOrbit

/-! # Two integer gradings on the E₈ roots

The secondary grading is the sum of simple-root coordinates.
All the positive representatives increase that grading.
-/

@[expose] public section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {k l : ℕ}

theorem level_eq (a : Fin 8 → ℕ) :
    E₈.level a = 2*a 0 + 3*a 1 + 4*a 2 + 6*a 3 + 5*a 4 + 4*a 5 + 3*a 6 + 2*a 7 := by
  simp [level,comark,rank,Fin.sum_univ_succ,add_assoc]

def stepLevel : Fin 120 → ℕ :=
  ![2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
    1,1,1,1,1,1,1,0,1,1,1,0,1,1,1,0,
    1,1,1,0,1,1,0,1,0,1,1,1,0,0,1,1,
    1,0,0,0,1,1,0,1,0,0,1,0,1,0,0,0,
    1,0,1,0,0,0,1,0,0,1,0,0,0,1,1,0,
    0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,
    0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,
    1,0,0,0,0,0,0,0]

theorem eps_level (i : Fin 120) : E₈.signedLevel (eps i) = stepLevel i := by
  simp only [signedLevel,rank,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  revert i
  decide +kernel

theorem stepLevel_le : ∀ i, stepLevel i ≤ 2 := by decide +kernel

theorem stepLevel_upper : ∀ i, stepLevel i = 2 ↔ i = 0 := by decide +kernel

theorem step_level_le (j : Bool × Fin 120) : E₈.signedLevel (step j) ≤ 2 := by
  rcases j with ⟨_ | _,j⟩ <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,map_neg] <;>
    rw [eps_level] <;> have := stepLevel_le j <;> omega

theorem step_level_le_one (j : Bool × Fin 120) (h : j ≠ (true,0)) :
    E₈.signedLevel (step j) ≤ 1 := by
  rcases j with ⟨_ | _,i⟩
  · simp only [step,Bool.false_eq_true,ite_false,map_neg]
    rw [eps_level]
    omega
  simp only [step,ite_true]
  rw [eps_level]
  have ht := stepLevel_le i
  have hn := (stepLevel_upper i).not.mpr (show i ≠ 0 from fun e => h (by rw [e]))
  omega

def size (a : Weight .E₈ k) : ℕ :=
  46*a.val 0 + 68*a.val 1 + 91*a.val 2 + 135*a.val 3 + 110*a.val 4 + 84*a.val 5 + 57*a.val 6 + 29*a.val 7

def stepSize : Fin 120 → ℕ :=
  ![29,28,27,26,25,24,23,23,22,22,21,21,20,20,19,19,
    19,18,18,18,17,17,17,17,16,16,16,16,15,15,15,15,
    14,14,14,14,13,13,13,13,13,12,12,12,12,12,11,11,
    11,11,11,11,10,10,10,10,10,10,9,9,9,9,9,9,
    8,8,8,8,8,8,7,7,7,7,7,7,7,6,6,6,
    6,6,6,6,5,5,5,5,5,5,5,4,4,4,4,4,
    4,4,3,3,3,3,3,3,3,2,2,2,2,2,2,2,
    1,1,1,1,1,1,1,1]

theorem stepSize_eq : ∀ i, (stepSize i : ℤ) = 46*eps i 0 + 68*eps i 1 + 91*eps i 2 + 135*eps i 3 + 110*eps i 4 + 84*eps i 5 + 57*eps i 6 + 29*eps i 7 := by decide +kernel

theorem size_eq_add (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) : size x = size a + stepSize i := by
  have e (j : Fin 8) : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun h j
  apply Nat.cast_injective (R := ℤ)
  unfold size
  push_cast
  rw [stepSize_eq,e,e,e,e,e,e,e,e]
  ring

theorem size_step (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) : size a < size x := by
  rw [size_eq_add a x i h]
  exact Nat.lt_add_of_pos_right ((show ∀ i, 0 < stepSize i from by decide) i)

theorem level_eq_add (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) :
    E₈.level x.val = E₈.level a.val + stepLevel i := by
  have e : (E₈.level x.val : ℤ) = E₈.level a.val + E₈.signedLevel (eps i) := by
    rw [← signedLevel_cast, ← signedLevel_cast, ← map_add]
    exact congrArg E₈.signedLevel h
  rw [eps_level] at e
  omega

theorem level_step (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) :
    E₈.level a.val ≤ E₈.level x.val ∧ E₈.level x.val ≤ E₈.level a.val + 2 := by
  rw [level_eq_add a x i h]
  have := stepLevel_le i
  omega

end CatLib.WZW.TypeE8

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:36:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.LongOrbit
public import CatLib.Models.WZW.Fields.TypeFDimension

/-! # A short-coordinate constituent of the F₄ adjoint square -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType OrbitRow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {k : ℕ} (h : 2 ≤ k)

def longRoots : Fin 24 → Fin 4 → ℤ :=
  ![![1,0,0,0],
    ![-1,1,0,0],
    ![0,-1,2,0],
    ![0,1,-2,2],
    ![1,-1,0,2],
    ![0,1,0,-2],
    ![-1,0,0,2],
    ![1,-1,2,-2],
    ![-1,0,2,-2],
    ![1,1,-2,0],
    ![-1,2,-2,0],
    ![2,-1,0,0],
    ![1,-2,2,0],
    ![-2,1,0,0],
    ![-1,-1,2,0],
    ![1,0,-2,2],
    ![-1,1,-2,2],
    ![1,0,0,-2],
    ![0,-1,0,2],
    ![-1,1,0,-2],
    ![0,-1,2,-2],
    ![0,1,-2,0],
    ![1,-1,0,0],
    ![-1,0,0,0]]

def wall : Fin 24 → Option (Fin 4) :=
  ![none,none,none,some 2,none,some 3,none,some 3,some 3,some 2,some 2,none,some 1,some 0,none,some 2,some 2,some 3,none,some 3,some 3,some 2,none,none]

theorem long_test : Test F₄ longRoots wall ![1,0,0,0] ![0,0,0,1] ![0,0,0,2] 1 := by
  constructor <;> decide +kernel

def theta : Weight F₄ k := ⟨![1,0,0,0],by rw [level_eq]; simp; omega⟩

def twice : Weight F₄ k := ⟨![0,0,0,2],by rw [level_eq]; simp; omega⟩

local notation "V" => vector (k := k) (by omega)
local notation "A" => theta h
local notation "Z" => twice h

theorem square : mult (A) (A) (Z) ≠ 0 := by
  have p : Test F₄ longRoots wall (A).degree (V).degree (Z).degree 1 := by
    have e0 : (A).degree = ![1,0,0,0] := by
      ext j; change Fin 4 at j; fin_cases j <;> rfl
    have e1 : (V).degree = ![0,0,0,1] := by
      ext j; change Fin 4 at j; fin_cases j <;> rfl
    have e2 : (Z).degree = ![0,0,0,2] := by
      ext j; change Fin 4 at j; fin_cases j <;> rfl
    rw [e0,e1,e2]
    exact long_test
  have av : (A) ≠ (V) := fun e => by
    have := congrArg (fun x : Weight F₄ k => x.val 0) e
    simp [theta,vector] at this
  have ao : (A) ≠ Weight.vacuum _ _ := fun e => by
    have := congrArg (fun x : Weight F₄ k => x.val 0) e
    simp [theta,Weight.vacuum] at this
  have vo : (V) ≠ Weight.vacuum _ _ := fun e => by
    have := congrArg (fun x : Weight F₄ k => x.val 3) e
    simp [vector,Weight.vacuum] at this
  have az : (Z) ≠ (A) := fun e => by
    have := congrArg (fun x : Weight F₄ k => x.val 0) e
    simp [theta,twice] at this
  have diff : (A).degree + (A).degree ≠ (Z).degree := fun e => by
    have := congrFun e 0
    simp [theta,twice,Weight.degree] at this
  have eq : (A).val = F₄.adjointLabel := by
    rw [adjointLabel_F₄]
    ext j
    change Fin 4 at j
    fin_cases j <;> rfl
  rw [mult_ne,p.square h av ao vo eq az diff]
  rw [← mult_cast,Int.cast_one]
  exact_mod_cast (Nat.succ_ne_zero (mult (V) (A) (Z)))

end CatLib.WZW.TypeF

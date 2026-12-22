/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:35:29 +08:00
-/
module

public import CatLib.Models.WZW.Fields.LongOrbit
public import CatLib.Models.WZW.Fields.TypeGDimension

/-! # A short-coordinate constituent of the G₂ adjoint square -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType OrbitRow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {k : ℕ} (h : 2 ≤ k)

def longRoots : Fin 6 → Fin 2 → ℤ :=
  ![![1,0],
    ![-1,3],
    ![2,-3],
    ![-2,3],
    ![1,-3],
    ![-1,0]]

def wall : Fin 6 → Option (Fin 2) :=
  ![none,none,some 1,some 0,some 1,none]

theorem long_test : Test G₂ longRoots wall ![1,0] ![0,1] ![0,2] 0 := by
  constructor <;> decide +kernel

def theta : Weight G₂ k := ⟨![1,0],by rw [level_eq]; simp; omega⟩

def twice : Weight G₂ k := ⟨![0,2],by rw [level_eq]; simp; omega⟩

local notation "V" => vector (k := k) (by omega)
local notation "A" => theta h
local notation "Z" => twice h

theorem square : mult (A) (A) (Z) ≠ 0 := by
  have p : Test G₂ longRoots wall (A).degree (V).degree (Z).degree 0 := by
    have e0 : (A).degree = ![1,0] := by
      ext j; change Fin 2 at j; fin_cases j <;> rfl
    have e1 : (V).degree = ![0,1] := by
      ext j; change Fin 2 at j; fin_cases j <;> rfl
    have e2 : (Z).degree = ![0,2] := by
      ext j; change Fin 2 at j; fin_cases j <;> rfl
    rw [e0,e1,e2]
    exact long_test
  have av : (A) ≠ (V) := fun e => by
    have := congrArg (fun x : Weight G₂ k => x.val 0) e
    simp [theta,vector] at this
  have ao : (A) ≠ Weight.vacuum _ _ := fun e => by
    have := congrArg (fun x : Weight G₂ k => x.val 0) e
    simp [theta,Weight.vacuum] at this
  have vo : (V) ≠ Weight.vacuum _ _ := fun e => by
    have := congrArg (fun x : Weight G₂ k => x.val 1) e
    simp [vector,Weight.vacuum] at this
  have az : (Z) ≠ (A) := fun e => by
    have := congrArg (fun x : Weight G₂ k => x.val 0) e
    simp [theta,twice] at this
  have diff : (A).degree + (A).degree ≠ (Z).degree := fun e => by
    have := congrFun e 0
    simp [theta,twice,Weight.degree] at this
  have eq : (A).val = G₂.adjointLabel := by
    rw [adjointLabel_G₂]
    ext j
    change Fin 2 at j
    fin_cases j <;> rfl
  rw [mult_ne,p.square h av ao vo eq az diff]
  have shift : (Z).degree = (A).degree + step (true,2) := by
    ext i
    change Fin 2 at i
    fin_cases i <;> rfl
  rw [vector_verlinde _ _ _ az,ite_eq_left ⟨_,shift⟩]
  norm_num

end CatLib.WZW.TypeG

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:37:55 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortGraphPair
public import CatLib.Modular.WZW.E8Adjoint

/-! # The first and third E₈ fundamental weights

Fourteen ordered pairs of roots have sum the first fundamental
weight. Match the pairs along simple roots fixing the sum, and
then use the exterior tensor at the first end node.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector
set_option backward.isDefEq.respectTransparency false

namespace E8Adjoint

/-- The signed contraction of the fourteen ordered pairs. -/
def matching : graph.Matching (Pi.single 0 1) (Fin 14) where
  x := ![0,1,2,3,4,5,6,7,8,11,13,16,19,23]
  y := ![23,19,16,13,11,8,7,6,5,4,3,2,1,0]
  r := ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13],
    ![0,1,2,3,4,6,5,8,7,9,10,11,12,13],
    ![0,1,2,3,4,7,8,5,6,9,10,11,12,13],
    ![0,1,2,3,5,4,6,7,9,8,10,11,12,13],
    ![0,1,2,4,3,5,6,7,8,10,9,11,12,13],
    ![0,1,3,2,4,5,6,7,8,9,11,10,12,13],
    ![0,2,1,3,4,5,6,7,8,9,10,12,11,13],
    ![1,0,2,3,4,5,6,7,8,9,10,11,13,12]]
  z := ![![0,1,1,2,2,2,2,2],
    ![0,1,1,2,2,2,2,1],
    ![0,1,1,2,2,2,1,1],
    ![0,1,1,2,2,1,1,1],
    ![0,1,1,2,1,1,1,1],
    ![0,1,1,1,1,1,1,1],
    ![0,0,1,1,1,1,1,1],
    ![0,1,0,1,1,1,1,1],
    ![0,0,0,1,1,1,1,1],
    ![0,0,0,0,1,1,1,1],
    ![0,0,0,0,0,1,1,1],
    ![0,0,0,0,0,0,1,1],
    ![0,0,0,0,0,0,0,1],
    ![0,0,0,0,0,0,0,0]]
  left := {
    bound := by decide +kernel
    noSecond := by intro s; cases s <;> decide +kernel
    inactive := by intro s; cases s <;> decide +kernel
    active := by intro s; cases s <;> decide +kernel }
  right := {
    bound := by decide +kernel
    noSecond := by intro s; cases s <;> decide +kernel
    inactive := by intro s; cases s <;> decide +kernel
    active := by intro s; cases s <;> decide +kernel }
  total := by decide +kernel
  distinct := by decide +kernel
  invol := by decide +kernel
  reflect := by decide +kernel
  shift := by decide +kernel

variable (k : ℕ)
local notation "D" => DynkinType.E₈.quantumDatum k
local notation "X" => WeightModule.tensor (adjoint k) (adjoint k)

theorem first_highest :
    GradedHighest (Pi.single 0 1) (X) (matching.contraction D valid) :=
  matching.highest D valid 13 (by decide +kernel)

theorem realizable_zero : Realizable D (Pi.single 0 1) := ⟨_, _, first_highest k⟩

theorem bound_four : ∀ b j, -4 ≤ (X).p.degree b j ∧ (X).p.degree b j ≤ 4 := by
  rintro ⟨b,c⟩ j
  change -4 ≤ (adjoint k).p.degree b j + (adjoint k).p.degree c j ∧
    (adjoint k).p.degree b j + (adjoint k).p.degree c j ≤ 4
  have := bound k b j
  have := bound k c j
  omega

theorem two_ne (i : Fin 8) : quantumInteger ℂ ((D).param i) 2 ≠ 0 := by
  intro h
  have hd := (DynkinType.E₈.quantumInteger_eq_zero_iff k i 2).mp h
  have he := Nat.le_of_dvd (by decide +kernel : 0 < 2) hd
  have hp := DynkinType.E₈.corootScale_pos i
  unfold DynkinType.corootScale at hp
  rw [DynkinType.dualCoxeter_E₈] at he
  have := Nat.le_mul_of_pos_left (k+30) hp
  omega

theorem realizable_two : Realizable D (Pi.single 2 1) := by
  refine ⟨_, _, (first_highest k).endNode_four (bound_four k) (two_ne k) _ ?_⟩
  funext j
  change fundamentalDegree (0 : Fin 8) j +
    (fundamentalDegree (0 : Fin 8) j + (1 : ℤ) * -CartanMatrix.E 8 0 j) =
      ((Pi.single (2 : Fin 8) 1 : Fin 8 → ℕ) j : ℤ)
  revert j
  decide

end E8Adjoint
end CatLib.WZW

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:45:16 +08:00
-/
module

public import CatLib.Models.WZW.Fields.AlcoveBranch
public import CatLib.Modular.WZW.TypeE7Fusion
public import CatLib.Modular.WZW.TypeE7Induction

/-! # Branching and affine symmetries for the minuscule E7 graph -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType AlcoveGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => E₇
local notation "L" => Weight (T) k
local notation "O" => Weight.vacuum (T) k
local notation "V" => vector hk
local notation "J" => Bool × Fin 28
local notation "D" => step

theorem generating : Generating (V) := by
  intro P h hs
  refine vector_induction ?_ h
  intro a b j e p
  apply hs _ _ _ p
  rw [mult_ne,vector_verlinde,ite_eq_left ⟨j,e⟩]
  exact one_ne_zero

theorem moves : Moves (V) (D) where
  generate := generating hk
  mult_eq a b := by
    apply Nat.cast_injective (R := ℂ)
    simp only [mult_cast,vector_verlinde,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero,Nat.cast_one]
  inj := by decide +kernel
  away := by decide +kernel
  exists_move := by decide +kernel
  symmetry := by
    have unique : ∀ (i : Fin 8) (j : J), Enabled (T) i ((D) j) →
        (∀ u, Enabled (T) i ((D) u) → u = j) → i = 0 ∨ i = 7 := by decide +kernel
    intro i j p q
    rcases unique i j p q with rfl|rfl
    · exact ⟨id,⟨fun _ _ h => h,fun _ => rfl,fun j => ⟨j,fun _ => rfl⟩⟩,rfl⟩
    exact ⟨![7,6,2,5,4,3,1,0],by constructor <;> decide +kernel,rfl⟩

end CatLib.WZW.TypeE7

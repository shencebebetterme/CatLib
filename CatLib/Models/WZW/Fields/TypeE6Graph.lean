/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:45:09 +08:00
-/
module

public import CatLib.Models.WZW.Fields.AlcoveBranch
public import CatLib.Modular.WZW.TypeE6Fusion
public import CatLib.Modular.WZW.TypeE6Induction

/-! # Branching and affine symmetries for the minuscule E6 graph -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType AlcoveGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => E₆
local notation "L" => Weight (T) k
local notation "O" => Weight.vacuum (T) k
local notation "V" => vector hk true
local notation "J" => Fin 27
local notation "D" => (fun j : Fin 27 => step (true,j))

theorem generating : Generating (V) := by
  intro P h hs
  refine vector_induction ?_ h
  rintro a b ⟨s,j⟩ e p
  have m : mult (vector hk s) a b ≠ 0 := by
    rw [mult_ne,vector_verlinde,ite_eq_left ⟨j,e⟩]; exact one_ne_zero
  cases s
  · have u : mult (V) (V) (vector hk false) ≠ 0 := by
      have d : (vector hk false).degree = (V).degree + step (true,14) := by
        rw [vector_degree,vector_degree]
        decide +kernel
      rw [mult_ne,vector_verlinde,ite_eq_left ⟨_,d⟩]
      exact one_ne_zero
    obtain ⟨c,g,f⟩ := support_assoc u m
    exact hs c b f (hs a c g p)
  exact hs a b m p

theorem moves : Moves (V) (D) where
  generate := generating hk
  mult_eq a b := by
    apply Nat.cast_injective (R := ℂ)
    simp only [mult_cast,vector_verlinde,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero,Nat.cast_one]
  inj := by decide +kernel
  away := by decide +kernel
  exists_move := by decide +kernel
  symmetry := by
    have unique : ∀ (i : Fin 7) (j : J), Enabled (T) i ((D) j) →
        (∀ u, Enabled (T) i ((D) u) → u = j) → i = 0 ∨ i = 1 ∨ i = 6 := by decide +kernel
    intro i j p q
    rcases unique i j p q with rfl|rfl|rfl
    · exact ⟨id,⟨fun _ _ h => h,fun _ => rfl,fun j => ⟨j,fun _ => rfl⟩⟩,rfl⟩
    · exact ⟨![1,6,3,5,4,2,0],by constructor <;> decide +kernel,rfl⟩
    exact ⟨![6,0,5,2,4,3,1],by constructor <;> decide +kernel,rfl⟩

end CatLib.WZW.TypeE6

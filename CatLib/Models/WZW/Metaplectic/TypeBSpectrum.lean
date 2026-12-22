/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:39:50 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.TypeBLinks
public import CatLib.Models.WZW.Metaplectic.Sector

/-! # The type B level-two spectrum and global dimension -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB.LevelTwo
open CategoryTheory DynkinType Corner Metaplectic Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Weight (T) 2
local notation "O" => Weight.vacuum (T) 2
local notation "V" => vector hn (k := 2) (by decide)
local notation "R" => vector hn (k := 1) le_rfl
local notation "J" => along (R) 2
local notation "G" => exterior hn (k := 2) le_rfl
local notation "m₀" => (n)
local notation "N" => (2*n+1)
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "χ" => characterBasis (T) 2

def points : Fin 2 ↪ L where
  toFun := ![O,J]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [left_distinct hn,Ne.symm (left_distinct hn)]

theorem points_dim (i : Fin 2) : (points hn i).qdim = 1 := by
  fin_cases i <;> simp [points,Corner.qdim (vector_integral hn)]

def spectrum : Spectrum (chain hn) 2 where
  points := points hn
  dim := points_dim hn
  distinct := distinct hn
  ends := by
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [points,left_block]
  left := by
    intro x h
    rw [left_block,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  right := by
    intro x h
    right
    have e : (chain hn).block (n+1) = {(G) n} := by
      change blocks (G) n {O,J} {(G) n} (n+1) = _
      simp [blocks]
    rwa [e,mem_singleton] at h

theorem global_dim : fusionGlobalFPDim (C := W (T) 2) ℂ = 4 * ((N : ℕ) : ℝ) := by
  have s (x : L) : value (R) x = 1 ∨ value (R) x = -1 := by
    rw [phase_vector]
    exact neg_one_pow_eq_or ℂ _
  rw [(spectrum hn).total (vector_sector hn _) (phase_self hn _) (vector_charge hn _)
    (by simp [left_block]) (left_distinct hn) s]
  push_cast
  ring

end CatLib.WZW.TypeB.LevelTwo

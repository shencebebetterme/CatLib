/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:48:03 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Special

/-! # The E₇ minuscule rule in every alcove

Induct first on level and then on height within a level. The two
exceptions to the ordinary arc argument are detected directly by
the list of targets reached for the first time.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

theorem solved_of_before (a : L) (b : Before hk a) : Solved hk a := by
  by_cases h : 11 ∈ newIndices a
  · apply solved_critical hk a b (a.val 0)
    norm_num [newIndices] at h
    ext i
    change Fin 7 at i
    fin_cases i <;> simp <;> omega
  by_cases h' : 12 ∈ newIndices a ∧ a.val 1 = 1
  · apply solved_fork hk a b
    norm_num [newIndices] at h'
    ext i
    change Fin 7 at i
    fin_cases i <;> simp <;> omega
  exact solved_regular hk a b h (fun h₁ h₂ => h' ⟨h₁,h₂⟩)

theorem solved_layer (a : L) (l : Layer hk (E₇.level a.val)) : Accurate a ∧ Solved hk a := by
  induction a using WellFounded.induction (measure (size (k := k))).wf with
  | h a ih =>
    have b : Before hk a := ⟨l,fun c h lt => ih c lt (h.symm ▸ l)⟩
    exact ⟨b.accurate hk,solved_of_before hk a b⟩

theorem all_rows (a : L) : Accurate a ∧ Solved hk a := by
  induction a using WellFounded.induction (measure (fun b : L => E₇.level b.val)).wf with
  | h a ih => exact solved_layer hk a ih

end CatLib.WZW.TypeE7

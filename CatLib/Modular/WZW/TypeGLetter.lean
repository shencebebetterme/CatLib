/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:58:49 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue

/-! # The six short roots of G₂

Node zero is long and node one short. The three positive short roots
are listed in decreasing height, starting with the short fundamental
weight and ending with the short simple root.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType
variable {k : ℕ} (hk : 1 ≤ k)
local notation "J" => Bool × Fin 3

def eps (i : Fin 3) : Fin 2 → ℤ := ![![0,1],![1,-1],![-1,2]] i

def step (j : J) : Fin 2 → ℤ := if j.1 then eps j.2 else -eps j.2

def vector : Weight .G₂ k := ⟨![0,1], by
  simpa [level,comark,rank,Fin.sum_univ_two] using hk⟩

theorem vector_level : G₂.level (vector hk).val = 1 := by
  simp [vector,level,comark,rank,Fin.sum_univ_two]

theorem vector_degree : (vector hk).degree = step (true,0) := by
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

theorem step_injective : Function.Injective step := by
  have h : ∀ i j : J, step i = step j → i = j := by decide
  exact fun i j => h i j

theorem step_ne_zero : ∀ i : J, step i ≠ 0 := by decide

theorem short_degree : eps 2 = G₂.cartan 1 := by
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

variable (k)

def letter (a : Fin 2 → ℕ) (j : Fin 3) : ℂ :=
  G₂.probePhase k a (G₂.dynkinCoordinates.symm (eps j))

def y (a : Fin 2 → ℕ) (j : Fin 3) : ℂ := letter k a j + (letter k a j)⁻¹

theorem letter_ne_zero (a : Fin 2 → ℕ) (j : Fin 3) : letter k a j ≠ 0 :=
  Complex.exp_ne_zero _

end CatLib.WZW.TypeG

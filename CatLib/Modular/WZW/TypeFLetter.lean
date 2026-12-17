/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:05:18 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue
public import CatLib.HopfAlgebra.Quantum.F4Vector

/-! # The twenty-four short roots of F₄

The positive letters are the first twelve entries of the short-root
graph. Its remaining nonzero vertices are their negatives. The two
weight-zero vertices are kept separate from these signed steps.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType QuantumGroup.F4Vector
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "J" => Bool × Fin 12

def eps (i : Fin 12) : Fin 4 → ℤ := label ⟨i.val,i.isLt.trans (by decide)⟩

def step (j : J) : Fin 4 → ℤ := if j.1 then eps j.2 else -eps j.2

def vector : Weight .F₄ k := ⟨Pi.single 3 1,by
  simpa [level,comark,rank,Pi.single_apply] using hk⟩

theorem vector_level : F₄.level (vector hk).val = 1 := by
  simp [vector,level,comark,rank,Pi.single_apply]

theorem vector_degree : (vector hk).degree = step (true,0) := by
  funext i
  change Fin 4 at i
  fin_cases i <;> rfl

theorem step_injective : Function.Injective step := by
  have h : ∀ i j : J, step i = step j → i = j := by decide +kernel
  exact fun i j => h i j

theorem step_ne_zero : ∀ j : J, step j ≠ 0 := by decide +kernel

theorem short_degree₂ : eps 11 = F₄.cartan 2 := by
  funext i
  change Fin 4 at i
  fin_cases i <;> rfl

theorem short_degree₃ : eps 10 = F₄.cartan 3 := by
  funext i
  change Fin 4 at i
  fin_cases i <;> rfl

theorem graph_weights : ∀ i : Fin 26, label i = 0 ∨ ∃ j : J, label i = step j := by
  decide +kernel

theorem zero_vertices : ∀ i : Fin 26, label i = 0 ↔ i = 12 ∨ i = 13 := by decide +kernel

theorem step_in_graph : ∀ j : J, ∃ i, label i = step j := by decide +kernel

variable (k)

def letter (a : Fin 4 → ℕ) (j : Fin 12) : ℂ :=
  F₄.probePhase k a (F₄.dynkinCoordinates.symm (eps j))

def y (a : Fin 4 → ℕ) (j : Fin 12) : ℂ := letter k a j + (letter k a j)⁻¹

theorem letter_ne_zero (a : Fin 4 → ℕ) (j : Fin 12) : letter k a j ≠ 0 :=
  Complex.exp_ne_zero _

end CatLib.WZW.TypeF

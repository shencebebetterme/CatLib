/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:22:05 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue
public import CatLib.Modular.WZW.MinusculeCriterion

/-! # The twenty-eight pairs of E₇ minuscule weights

The plus representatives have positive ordinary height. Entries 0
through 11 raise the level and the rest preserve it. Each group is
sorted by decreasing height, breaking ties lexicographically by the
simple-root coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {k : ℕ} (hk : 1 ≤ k)

def eps : Fin 28 → Fin 7 → ℤ :=
  ![![0,0,0,0,0,0,1], ![0,0,0,0,0,1,-1],
    ![0,0,0,0,1,-1,0], ![0,0,0,1,-1,0,0],
    ![0,1,1,-1,0,0,0], ![1,1,-1,0,0,0,0],
    ![0,-1,1,0,0,0,0], ![1,-1,-1,1,0,0,0],
    ![1,0,0,-1,1,0,0], ![1,0,0,0,-1,1,0],
    ![1,0,0,0,0,-1,1], ![1,0,0,0,0,0,-1],
    ![-1,1,0,0,0,0,0], ![-1,-1,0,1,0,0,0],
    ![-1,0,1,-1,1,0,0], ![-1,0,1,0,-1,1,0],
    ![0,0,-1,0,1,0,0], ![-1,0,1,0,0,-1,1],
    ![0,0,-1,1,-1,1,0], ![-1,0,1,0,0,0,-1],
    ![0,0,-1,1,0,-1,1], ![0,1,0,-1,0,1,0],
    ![0,0,-1,1,0,0,-1], ![0,1,0,-1,1,-1,1],
    ![0,-1,0,0,0,1,0], ![0,1,0,-1,1,0,-1],
    ![0,1,0,0,-1,0,1], ![0,-1,0,0,1,-1,1]]

def step (j : Bool × Fin 28) : Fin 7 → ℤ := if j.1 then eps j.2 else -eps j.2

def vector : Weight .E₇ k := ⟨Pi.single 6 1,by
  simpa [level,comark,rank,Pi.single_apply] using hk⟩

theorem vector_level : E₇.level (vector hk).val = 1 := by
  simp [vector,level,comark,rank,Pi.single_apply]

theorem vector_minuscule : (vector hk).IsMinuscule := by
  rw [Weight.minuscule_iff_of_simply_laced _ rfl,vector_level]

theorem vector_degree : (vector hk).degree = step (true,0) := by
  ext i
  change Fin 7 at i
  fin_cases i <;> rfl

theorem step_injective : Function.Injective step := by
  have e : ∀ i j, step i = step j → i = j := by decide +kernel
  exact fun i j => e i j

theorem step_ne_zero : ∀ j, step j ≠ 0 := by decide +kernel

variable (k)

def letter (a : Fin 7 → ℕ) (j : Fin 28) : ℂ :=
  E₇.probePhase k a (E₇.dynkinCoordinates.symm (eps j))

def y (a : Fin 7 → ℕ) (j : Fin 28) : ℂ := letter k a j + (letter k a j)⁻¹

theorem letter_ne_zero (a : Fin 7 → ℕ) (j : Fin 28) : letter k a j ≠ 0 :=
  Complex.exp_ne_zero _

end CatLib.WZW.TypeE7

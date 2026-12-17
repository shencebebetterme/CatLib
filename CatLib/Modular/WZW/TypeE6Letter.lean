/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:34:15 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue
public import CatLib.Modular.WZW.MinusculeCriterion

/-! # The two minuscule weight tables of E₆

The first table starts at fundamental node zero. It is ordered by
decreasing level, height, then simple-root coordinates. Negating
it gives the table for node five. The diagram involution exchanges
the tables and acts on their indices by `dualIndex`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {k : ℕ} (hk : 1 ≤ k)

def eps : Fin 27 → Fin 6 → ℤ :=
  ![![1,0,0,0,0,0], ![-1,0,1,0,0,0], ![0,0,-1,1,0,0],
    ![0,1,0,-1,1,0], ![0,1,0,0,-1,1], ![0,1,0,0,0,-1],
    ![0,-1,0,0,1,0], ![0,-1,0,1,-1,1], ![0,-1,0,1,0,-1],
    ![0,0,1,-1,0,1], ![0,0,1,-1,1,-1], ![1,0,-1,0,0,1],
    ![0,0,1,0,-1,0], ![1,0,-1,0,1,-1], ![-1,0,0,0,0,1],
    ![1,0,-1,1,-1,0], ![-1,0,0,0,1,-1], ![1,1,0,-1,0,0],
    ![-1,0,0,1,-1,0], ![-1,1,1,-1,0,0], ![0,1,-1,0,0,0],
    ![1,-1,0,0,0,0], ![-1,-1,1,0,0,0], ![0,-1,-1,1,0,0],
    ![0,0,0,-1,1,0], ![0,0,0,0,-1,1], ![0,0,0,0,0,-1]]

def step (j : Bool × Fin 27) : Fin 6 → ℤ := if j.1 then eps j.2 else -eps j.2

def dualNode : Fin 6 → Fin 6 := ![5,1,4,3,2,0]

def dualIndex : Fin 27 → Fin 27 :=
  ![26,25,24,23,22,21,20,19,17,18,15,16,12,13,14,10,11,8,9,7,6,5,4,3,2,1,0]

theorem dualNode_involutive : Function.Involutive dualNode := by
  intro i
  revert i
  decide

theorem dualIndex_involutive : Function.Involutive dualIndex := by
  intro i
  revert i
  decide

theorem dual_step : ∀ s j i, step (!s,dualIndex j) i = step (s,j) (dualNode i) :=
  by decide +kernel

theorem neg_step (s : Bool) (j : Fin 27) : step (!s,j) = -step (s,j) := by
  cases s <;> simp [step]

theorem step_injective : Function.Injective step := by
  have e : ∀ i j, step i = step j → i = j := by decide +kernel
  exact fun i j => e i j

theorem step_ne_zero : ∀ j, step j ≠ 0 := by decide +kernel

def topIndex (s : Bool) : Fin 27 := if s then 0 else 26

def vector (s : Bool) : Weight .E₆ k := ⟨Pi.single (if s then 0 else 5) 1,by
  cases s <;> simpa [level,comark,rank,Pi.single_apply] using hk⟩

theorem vector_level (s : Bool) : E₆.level (vector hk s).val = 1 := by
  cases s <;> simp [vector,level,comark,rank,Pi.single_apply]

theorem vector_minuscule (s : Bool) : (vector hk s).IsMinuscule := by
  rw [Weight.minuscule_iff_of_simply_laced _ rfl,vector_level]

theorem vector_degree (s : Bool) : (vector hk s).degree = step (s,topIndex s) := by
  ext i
  change Fin 6 at i
  cases s <;> fin_cases i <;> rfl

variable (k)

def letter (a : Fin 6 → ℕ) (j : Fin 27) : ℂ :=
  E₆.probePhase k a (E₆.dynkinCoordinates.symm (eps j))

theorem letter_ne_zero (a : Fin 6 → ℕ) (j : Fin 27) : letter k a j ≠ 0 :=
  Complex.exp_ne_zero _

end CatLib.WZW.TypeE6

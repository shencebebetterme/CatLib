/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:52:11 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Graph
public import CatLib.Modular.WZW.ProbeValue

/-! # The 120 pairs of E₈ roots

Use the positive vertices of the adjoint graph in descending height.
The signed letters are precisely its nonzero vertices.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType QuantumGroup.E8Vector
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def eps (i : Fin 120) : Fin 8 → ℤ := label ⟨i.val,by omega⟩

def step (j : Bool × Fin 120) : Fin 8 → ℤ := if j.1 then eps j.2 else -eps j.2

def vertex (j : Bool × Fin 120) : Fin 248 :=
  if j.1 then ⟨j.2.val,by omega⟩ else ⟨247-j.2.val,by omega⟩

theorem vertex_label : ∀ j, label (vertex j) = step j := by decide +kernel

theorem vertex_injective : Function.Injective vertex := by
  rintro ⟨s,i⟩ ⟨t,j⟩ e
  have h := congrArg Fin.val e
  cases s <;> cases t <;> simp [vertex] at h ⊢ <;> omega

theorem step_ne_zero (j : Bool × Fin 120) : step j ≠ 0 := by
  rw [← vertex_label,ne_eq,zero_vertices]
  rintro ⟨i,hi⟩
  have h := congrArg Fin.val hi
  unfold vertex at h
  split at h <;> simp [zeroVertex] at h <;> omega

theorem step_injective : Function.Injective step := by
  intro i j h
  rw [← vertex_label,← vertex_label] at h
  exact vertex_injective (label_unique _ _ ((vertex_label j).trans_ne (step_ne_zero j)) h)

variable (k : ℕ)

def letter (a : Fin 8 → ℕ) (j : Fin 120) : ℂ :=
  E₈.probePhase k a (E₈.dynkinCoordinates.symm (eps j))

def y (a : Fin 8 → ℕ) (j : Fin 120) : ℂ := letter k a j + (letter k a j)⁻¹

theorem letter_ne_zero (a : Fin 8 → ℕ) (j : Fin 120) : letter k a j ≠ 0 :=
  Complex.exp_ne_zero _

end CatLib.WZW.TypeE8

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:54 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue

/-! # Vector letters and fundamental labels of type C

The vector weights are the signed coordinate letters. The positive
ones are indexed from the highest weight down to the long simple root.
Their torus parameters have order dividing twice the shifted level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open DynkinType
variable {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
local notation "T" => C n hn

def eps (j : Fin n) : Fin n → ℤ :=
  fun i => (if j = i then 1 else 0) - (if j.val = i.val+1 then 1 else 0)

theorem eps_step (j l : Fin n) (h : j.val+1 = l.val) : eps l + (T).cartan j = eps j := by
  ext i
  simp only [eps, cartan, CartanMatrix.C, Matrix.of_apply, Pi.add_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem eps_last (j : Fin n) (h : j.val+1 = n) : eps j + eps j = (T).cartan j := by
  ext i
  simp only [eps, cartan, CartanMatrix.C, Matrix.of_apply, Pi.add_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- Fundamental label with one-based index `r`, with `r = 0` for the unit. -/
def exteriorLabel (r : ℕ) (i : Fin n) : ℕ := if i.val+1 = r then 1 else 0

theorem exterior_level (r : ℕ) : (T).level (exteriorLabel r) ≤ 1 := by
  by_cases h : ∃ i : Fin n, i.val + 1 = r
  · obtain ⟨i,rfl⟩ := h
    have e : (exteriorLabel (i.val+1) : Fin n → ℕ) = Pi.single i 1 := by
      ext j
      simp [exteriorLabel, Pi.single_apply, Fin.ext_iff]
    rw [e]
    simp [level, Pi.single_apply, comark]
  · push Not at h
    simp [level, exteriorLabel, h]

def exterior {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : Weight (T) k :=
  ⟨exteriorLabel r,(exterior_level hn r).trans hk⟩

def letter (a : Fin n → ℕ) (j : Fin n) : ℂ :=
  (T).probePhase k a ((T).dynkinCoordinates.symm (eps j))

theorem letter_ne_zero (a : Fin n → ℕ) (j : Fin n) :
    letter hn k a j ≠ 0 := Complex.exp_ne_zero _

def position (a : Fin n → ℕ) (j : Fin n) : ℕ := ∑ i with j ≤ i, (a i+1)

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ↑(2 * (T).shiftedLevel k))

theorem v_primitive : IsPrimitiveRoot (v hn k) (2 * (T).shiftedLevel k) := by
  have := (T).shiftedLevel_pos k
  exact Complex.isPrimitiveRoot_exp _ (by omega)

theorem v_ne_zero : v hn k ≠ 0 := Complex.exp_ne_zero _

theorem v_ne_one : v hn k ≠ 1 := by
  have hp := (T).shiftedLevel_pos k
  have he : orderOf (v hn k) = 2 * (T).shiftedLevel k := (v_primitive hn k).eq_orderOf.symm
  intro h
  rw [h, orderOf_one] at he
  omega

end CatLib.WZW.TypeC

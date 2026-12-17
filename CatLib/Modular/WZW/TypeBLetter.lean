/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:44:49 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue
public import CatLib.Modular.WZW.MinusculeCriterion

/-! # Vector letters, spin and exterior labels in type B

The short simple root is εₙ. The vector representation has nonzero
weights ±εⱼ and the integral column of size n is twice the spin label.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
local notation "T" => B n hn

def eps (j : Fin n) : Fin n → ℤ :=
  fun i => (if j = i then if i.val+1 = n then 2 else 1 else 0)
    - (if j.val = i.val+1 then 1 else 0)

def step (j : Bool × Fin n) : Fin n → ℤ := if j.1 then eps j.2 else -eps j.2

theorem eps_step (j l : Fin n) (h : j.val+1 = l.val) : eps l + (T).cartan j = eps j := by
  ext i
  simp only [eps, cartan, CartanMatrix.B, Matrix.of_apply, Pi.add_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem eps_last (j : Fin n) (hj : j.val+1 = n) : eps j = (T).cartan j := by
  ext i
  simp only [eps, cartan, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

def vector (hk : 1 ≤ k) : Weight (T) k :=
  ⟨Pi.single ⟨0,by change 0 < n; omega⟩ 1, by
    simpa [level,Pi.single_apply,comark] using hk⟩

def spinNode : Fin n := ⟨n-1,by omega⟩

theorem spin_comark : (T).comark (spinNode hn) = 1 := by
  simp only [comark, spinNode, rank]
  split_ifs <;> omega

def spin (hk : 1 ≤ k) : Weight (T) k :=
  ⟨Pi.single (spinNode hn) 1, by simpa [level,Pi.single_apply,spin_comark] using hk⟩

theorem spin_minuscule (hk : 1 ≤ k) : (spin hn hk).IsMinuscule := by
  rw [Weight.minuscule_iff]
  simp [spin, Weight.dualLevel, Pi.single_apply]
  change (C n hn).mark (spinNode hn) ≤ 1
  simp [mark,comark,corootScale,d,lacing,spinNode,show n-1+1 = n by omega]

def exteriorLabel (r : ℕ) (i : Fin n) : ℕ :=
  if i.val+1 = r then if i.val+1 = n then 2 else 1 else 0

theorem exterior_level (r : ℕ) : (T).level (exteriorLabel r) ≤ 2 := by
  by_cases he : r = n
  · have e : (exteriorLabel r : Fin n → ℕ) = Pi.single (spinNode hn) 2 := by
      ext i
      simp only [exteriorLabel,Pi.single_apply,spinNode,Fin.ext_iff]
      split_ifs <;> omega
    rw [e]
    simp [level,Pi.single_apply,spin_comark]
  by_cases h : ∃ i : Fin n, i.val+1 = r
  · obtain ⟨i,rfl⟩ := h
    have e : (exteriorLabel (i.val+1) : Fin n → ℕ) = Pi.single i 1 := by
      ext j
      simp only [exteriorLabel,Pi.single_apply,Fin.ext_iff]
      split_ifs <;> omega
    rw [e]
    simp [level,Pi.single_apply,comark]
    split <;> decide
  push Not at h
  simp [level,exteriorLabel,h]

def exterior (hk : 2 ≤ k) (r : ℕ) : Weight (T) k :=
  ⟨exteriorLabel r,(exterior_level hn r).trans hk⟩

variable (k)

def letter (a : Fin n → ℕ) (j : Fin n) : ℂ :=
  (T).probePhase k a ((T).dynkinCoordinates.symm (eps j))

theorem letter_ne_zero (a : Fin n → ℕ) (j : Fin n) :
    letter hn k a j ≠ 0 := Complex.exp_ne_zero _

def y (a : Fin n → ℕ) (j : Fin n) : ℂ :=
  letter hn k a j + (letter hn k a j)⁻¹

def v : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (T).shiftedLevel k)

theorem v_primitive : IsPrimitiveRoot (v hn k) ((T).shiftedLevel k) :=
  Complex.isPrimitiveRoot_exp _ ((T).shiftedLevel_pos k).ne'

theorem v_ne_zero : v hn k ≠ 0 := Complex.exp_ne_zero _

theorem v_ne_one : v hn k ≠ 1 := by
  have hp : 1 < (T).shiftedLevel k := (T).one_lt_dualCoxeter.trans_le (Nat.le_add_left _ _)
  have he := (v_primitive hn k).eq_orderOf
  intro h
  rw [h, orderOf_one] at he
  omega

end CatLib.WZW.TypeB

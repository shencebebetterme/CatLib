/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:28:58 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue
public import CatLib.Modular.WZW.MinusculeCriterion

/-! # Vector letters, spin and exterior labels in type D

The last two roots are εₙ₋₁ − εₙ and εₙ₋₁ + εₙ. The spin label with
all positive signs has the last node. Integral columns of sizes n−1
and n have highest labels equal to the sum of the two spins and twice
the positive spin, respectively.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 4 ≤ n) {k : ℕ}
local notation "T" => D n hn

def eps (j : Fin n) : Fin n → ℤ :=
  fun i => (if j = i then 1 else 0) - (if j.val = i.val+1 then 1 else 0) +
    (if i.val+1 = n ∧ j.val+2 = n then 1 else 0)

def step (j : Bool × Fin n) : Fin n → ℤ := if j.1 then eps j.2 else -eps j.2

theorem eps_step (j l : Fin n) (h : j.val+1 = l.val) : eps l + (T).cartan j = eps j := by
  ext i
  simp only [eps, cartan, CartanMatrix.D, Matrix.of_apply, Pi.add_apply, Fin.ext_iff]
  grind

theorem eps_last (j l : Fin n) (hj : j.val+2 = n) (hl : l.val+1 = n) :
    eps j + eps l = (T).cartan l := by
  ext i
  simp only [eps, cartan, CartanMatrix.D, Matrix.of_apply, Pi.add_apply, Fin.ext_iff]
  simp only [hj, hl, show l.val + 2 ≠ n by omega, and_true, and_false,
    show ¬n ≤ 2 by omega, show ¬l.val+2 < n by omega, show l.val+3 ≠ n by omega,
    or_true, false_and, ite_false]
  split_ifs <;> omega

def vector (hk : 1 ≤ k) : Weight (T) k :=
  ⟨Pi.single ⟨0,by change 0 < n; omega⟩ 1, by
    simpa [level,Pi.single_apply,comark] using hk⟩

theorem vector_minuscule (hk : 1 ≤ k) : (vector hn hk).IsMinuscule := by
  rw [Weight.minuscule_iff_of_simply_laced _ rfl]
  simp [vector,level,Pi.single_apply,comark]

def spinNode (s : Bool) : Fin n := ⟨if s then n-1 else n-2, by split <;> omega⟩

theorem spin_comark (s : Bool) : (T).comark (spinNode hn s) = 1 := by
  simp only [comark, spinNode, rank]
  split_ifs <;> omega

def spin (hk : 1 ≤ k) (s : Bool) : Weight (T) k :=
  ⟨Pi.single (spinNode hn s) 1, by simpa [level,Pi.single_apply,spin_comark] using hk⟩

theorem spin_minuscule (hk : 1 ≤ k) (s : Bool) : (spin hn hk s).IsMinuscule := by
  rw [Weight.minuscule_iff_of_simply_laced _ rfl]
  simp [spin,level,Pi.single_apply,spin_comark]

def exteriorLabel (r : ℕ) (i : Fin n) : ℕ :=
  if i.val+1 = n then if r = n then 2 else if r+1 = n then 1 else 0
  else if i.val+1 = r then 1 else 0

theorem exterior_level (r : ℕ) : (T).level (exteriorLabel r) ≤ 2 := by
  by_cases he : r = n
  · have e : (exteriorLabel r : Fin n → ℕ) = Pi.single (spinNode hn true) 2 := by
      ext i
      simp only [exteriorLabel,Pi.single_apply,spinNode,Fin.ext_iff,ite_true]
      split_ifs <;> omega
    rw [e]
    simp [level,Pi.single_apply,spin_comark]
  by_cases hp : r+1 = n
  · have e : (exteriorLabel r : Fin n → ℕ) =
        Pi.single (spinNode hn true) 1 + Pi.single (spinNode hn false) 1 := by
      ext i
      simp only [exteriorLabel,Pi.single_apply,Pi.add_apply,spinNode,Fin.ext_iff,
        Bool.false_eq_true, ite_true, ite_false]
      split_ifs <;> omega
    rw [e]
    simp [level,mul_add,Finset.sum_add_distrib,Pi.single_apply,spin_comark]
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
  simp [level,exteriorLabel,he,hp,h]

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

end CatLib.WZW.TypeD

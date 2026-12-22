/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:11:18 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCWeights
public import CatLib.Models.WZW.Fields.RealCyclotomic

/-! # Cyclotomic bound on every symplectic character value -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "V" => exterior hn hk 1

local notation "L" => Fin n → ℤ

def value (hn : 2 ≤ n) (k : ℕ) (a : Fin n → ℕ) (x : L) :=
  (C n hn).probePhase k a ((C n hn).dynkinCoordinates.symm x)

theorem value_add (a : Fin n → ℕ) (x y : L) :
    value hn k a (x+y) = value hn k a x * value hn k a y := by
  unfold value
  rw [lattice_add]
  exact map_mul (weightExponential (T).levelForm.form κ ((T).shiftWeight a))
    (Multiplicative.ofAdd ((T).dynkinCoordinates.symm x))
    (Multiplicative.ofAdd ((T).dynkinCoordinates.symm y))

theorem value_zero (a : Fin n → ℕ) : value hn k a 0 = 1 := by
  have e := value_add hn (k := k) a 0 0
  rw [add_zero] at e
  exact mul_left_cancel₀ (show value hn k a 0 ≠ 0 from Complex.exp_ne_zero _)
    (e.symm.trans (mul_one _).symm)

theorem value_neg (a : Fin n → ℕ) (x : L) : value hn k a (-x) = (value hn k a x)⁻¹ := by
  unfold value
  rw [root_neg,phase_neg]

theorem value_letter (a : Fin n → ℕ) (i : Fin n) :
    value hn k a (eps i) = v hn k ^ position a i := letter_eq hn k a i

theorem value_mem (a : Fin n → ℕ) (x : L) :
    value hn k a x ∈ cyclotomic (2*κ) := by
  let K := cyclotomic (2*κ)
  have h : v hn k ∈ K := mem_adjoin_simple_self ℚ _
  refine eps_induction (fun y => value hn k a y ∈ K) ?_ ?_ ?_ ?_ x
  · rw [value_zero]; exact K.one_mem
  · intro x y hx hy; rw [value_add]; exact K.mul_mem hx hy
  · intro x hx; rw [value_neg]; exact K.inv_mem hx
  · intro i; rw [value_letter]; exact K.toSubfield.pow_mem h _

theorem eigenvalueField_le : eigenvalueField (T) k ≤ SlTwo.realField (2*κ) := by
  refine real_upper (Nat.mul_pos (by decide) ((T).shiftedLevel_pos k)) ?_ (charge_eq hn)
  apply (eigenvalueField_le_iff _).mpr
  intro a b
  rw [← a.actualCharacter_eq b ((T).characters a),Weight.actualCharacter]
  exact IntermediateField.sum_mem _ fun _ _ => value_mem hn b.val _

end CatLib.WZW.TypeC

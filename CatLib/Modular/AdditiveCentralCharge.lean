/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:17:11 +08:00

Copyright 2026 Anthropic PBC. Apache-2.0.
The rational circle and phase computations are adapted from quantum-topology
4934c65, TensorCat/GaussSum.lean and Lemmas/TensorCat/GaussSum.lean.
-/
module

public import CatLib.Modular.ColumnCharge
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Additive central charge

The normalized Gauss sum of a modular category is a root of unity. Its unique
rational logarithm modulo eight is the additive central charge. We use the
convention of quantum-topology 4934c65, R0490, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical

theorem coe_charge_eq_iff (q r : ℚ) :
    (q : AddCircle (8 : ℚ)) = r ↔
      Complex.exp (2 * Real.pi * Complex.I * q / 8) =
        Complex.exp (2 * Real.pi * Complex.I * r / 8) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff,
    Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul]
  have h : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)) Complex.I_ne_zero
  constructor
  · intro e
    rw [show q = r + n * 8 by linarith, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
      Rat.cast_ofNat]
    ring
  · intro e
    apply Rat.cast_injective (α := ℂ)
    push_cast
    apply mul_left_cancel₀ h
    linear_combination -8 * e

/-- Exponentiation in the convention `ξ = exp(2πi c / 8)`. -/
def chargePhase : AddCircle (8 : ℚ) → ℂ :=
  Quotient.lift (fun q : ℚ => Complex.exp (2 * Real.pi * Complex.I * q / 8))
    fun q r h => (coe_charge_eq_iff q r).mp (Quotient.sound h)

theorem chargePhase_coe (q : ℚ) :
    chargePhase q = Complex.exp (2 * Real.pi * Complex.I * q / 8) := rfl

@[simp] theorem chargePhase_zero : chargePhase 0 = 1 := by
  change chargePhase ((0 : ℚ) : AddCircle (8 : ℚ)) = 1
  rw [chargePhase_coe]
  simp

theorem chargePhase_add (c d : AddCircle (8 : ℚ)) :
    chargePhase (c + d) = chargePhase c * chargePhase d := by
  refine Quotient.inductionOn₂ c d ?_
  intro q r
  change chargePhase ((q : AddCircle (8 : ℚ)) + (r : AddCircle (8 : ℚ))) =
    chargePhase q * chargePhase r
  rw [← AddCircle.coe_add, chargePhase_coe, chargePhase_coe, chargePhase_coe, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chargePhase_nsmul (n : ℕ) (c : AddCircle (8 : ℚ)) :
    chargePhase (n • c) = chargePhase c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, chargePhase_add, ih, pow_succ]

theorem chargePhase_injective : Function.Injective chargePhase := by
  intro x y
  exact Quotient.inductionOn₂ x y fun q r => (coe_charge_eq_iff q r).mpr

/-- Every root of unity has a rational logarithm in this convention. -/
theorem exists_chargePhase {z : ℂ} (h : IsOfFinOrder z) :
    ∃ c, chargePhase c = z := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have nz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at e
    exact zero_ne_one e
  obtain ⟨m,em⟩ := Complex.exp_eq_one_iff.mp
    (show Complex.exp (n * Complex.log z) = 1 by rw [Complex.exp_nat_mul, Complex.exp_log nz, e])
  refine ⟨↑(8 * m / n : ℚ), ?_⟩
  rw [chargePhase_coe]
  refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_log nz)
  push_cast
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linear_combination -em

/-- The rational logarithm of a phase, taken to be zero outside the roots of unity. -/
def chargeOfPhase (z : ℂ) : AddCircle (8 : ℚ) :=
  if h : ∃ c, chargePhase c = z then h.choose else 0

@[simp] theorem chargeOfPhase_chargePhase (c : AddCircle (8 : ℚ)) :
    chargeOfPhase (chargePhase c) = c := by
  have h : ∃ d, chargePhase d = chargePhase c := ⟨c,rfl⟩
  rw [chargeOfPhase, dite_eq_left h]
  exact chargePhase_injective h.choose_spec

theorem chargePhase_chargeOfPhase {z : ℂ} (h : IsOfFinOrder z) :
    chargePhase (chargeOfPhase z) = z := by
  obtain ⟨c, rfl⟩ := exists_chargePhase h
  rw [chargeOfPhase_chargePhase]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)

/-- The additive central charge of a complex ribbon fusion category. -/
def additiveCentralCharge : AddCircle (8 : ℚ) :=
  chargeOfPhase (multiplicativeCentralCharge r)

/-- Modularity ensures that exponentiating the charge recovers the normalized Gauss sum. -/
theorem chargePhase_additiveCentralCharge (hm : r.IsModular ℂ) :
    chargePhase (additiveCentralCharge r) = multiplicativeCentralCharge r :=
  chargePhase_chargeOfPhase (centralCharge_torsion r hm)

theorem additiveCentralCharge_eq_iff (hm : r.IsModular ℂ) (q : ℚ) :
    additiveCentralCharge r = q ↔
      multiplicativeCentralCharge r = Complex.exp (2 * Real.pi * Complex.I * q / 8) := by
  rw [← chargePhase_injective.eq_iff, chargePhase_additiveCentralCharge r hm, chargePhase_coe]

end CatLib.FusionCenter

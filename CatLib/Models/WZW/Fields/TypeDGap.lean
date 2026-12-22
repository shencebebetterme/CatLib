/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:48:19 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDSimple
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Another exception to Proposition 4.7 in even type D -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open SlTwo (realField)

theorem real_double_ne {m : ℕ} (hm : 2 < m) (even : Even m) :
    realField (2*m) ≠ realField m := by
  have c : m.Coprime (m+1) := by simp
  have cop := (c.coprime_dvd_left (even_iff_two_dvd.mp even)).mul_left c
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism (by omega) cop
  have prim : IsPrimitiveRoot (zeta (2*m)) (2*m) :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have smaller : IsPrimitiveRoot (zeta m) m :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have e : σ (zeta m) = zeta m := by
    rw [hσ _ (by rw [mul_comm,pow_mul,smaller.pow_eq_one,one_pow]),
      pow_succ,smaller.pow_eq_one,one_mul]
  intro eq
  have fix (x : ℂ) (hx : x ∈ realField (2*m)) : σ.toRingEquiv x = x := by
    rw [eq] at hx
    exact cyclotomic_agree σ.toRingEquiv (RingEquiv.refl ℂ) e (real_le_cyclotomic _ hx)
  have alt := zeta_alternatives _ fix
  change σ (zeta (2*m)) = _ ∨ σ (zeta (2*m)) = _ at alt
  rw [hσ _ prim.pow_eq_one] at alt
  have nz : zeta (2*m) ≠ 0 := Complex.exp_ne_zero _
  rcases alt with h|h
  · apply prim.pow_ne_one_of_pos_of_lt (by omega : m ≠ 0) (by omega)
    apply mul_right_cancel₀ nz
    rw [← pow_succ,h,one_mul]
  apply prim.pow_ne_one_of_pos_of_lt (by omega : m+2 ≠ 0) (by omega)
  rw [pow_succ,h,inv_mul_cancel₀ nz]

end CatLib.WZW

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "X" => vector hn hk
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false
local notation "P" => spin hn hk true

variable [Fintype (SimpleClass (W (.D n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ


/-- In ranks divisible by four the two fields differ at every even level above two. -/
theorem verlinde_ne_simple (hn4 : 4 ∣ n) (hk' : 3 ≤ k) (he : Even k) :
    eigenvalueField (T) k ≠ (B).simpleFPField := by
  have h := Nat.dvd_iff_mod_eq_zero.mp hn4
  have e : κ = k+(2*n-2) := by rw [shiftedLevel,dualCoxeter_D]
  rw [even_verlinde hn (by rw [Nat.even_iff]; omega) hk',simple_field hn hk',
    ite_eq_right (by omega : ¬ (2 ≤ n % 4 ∧ Even κ))]
  rw [Nat.even_iff] at he
  exact real_double_ne (by omega) (by rw [Nat.even_iff]; omega)

end CatLib.WZW.TypeD

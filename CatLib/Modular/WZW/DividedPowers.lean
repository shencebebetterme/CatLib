/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:48:10 +08:00
-/
module

public import CatLib.Modular.WZW.QuantumDatum
public import CatLib.HopfAlgebra.Quantum.DividedPowerComparison

/-! # The divided-power specialization at WZW parameters

For every finite Dynkin type and level, the first zero of the quantum
factorial at node `i` occurs at `ℓᵢ = (D/dᵢ)(k+h∨)`. Ordinary root
powers vanish there. The divided generators are defined for every
exponent, and below `ℓᵢ` agree with the ordinary factorial quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open QuantumGroup QuantumGroup.Lusztig
variable (t : DynkinType) (k : ℕ)

/-- Lusztig's specialization at `exp(πi/(D(k+h∨)))`. -/
abbrev restricted := Specialized (t.quantumDatum k)

theorem restricted_hasBijectiveAntipode : HasBijectiveAntipode ℂ (t.restricted k) :=
  Lusztig.hasBijectiveAntipode (t.quantumDatum k)

/-- The image of the ordinary Drinfeld–Jimbo generators inside the specialization. -/
abbrev toRestricted : U (t.quantumDatum k) →ₐ[ℂ] t.restricted k :=
  fromOrdinary (t.quantumDatum k)

/-- The same map bundled with preservation of comultiplication and counit. -/
abbrev toRestrictedBialgHom : U (t.quantumDatum k) →ₐc[ℂ] t.restricted k :=
  fromOrdinaryBialgHom (t.quantumDatum k)

/-- Order of the squared local parameter, in the chosen root normalization. -/
def rootOrder (i : Fin t.rank) : ℕ := t.lacing / t.d i * (k + t.dualCoxeter)

theorem rootOrder_pos (i : Fin t.rank) : 0 < t.rootOrder k i :=
  Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd t.lacing_pos (t.d_dvd_lacing i)) (t.d_pos i))
    (Nat.add_pos_right _ t.dualCoxeter_pos)

theorem quantumFactorial_eq_zero_iff (i : Fin t.rank) (n : ℕ) :
    quantumFactorial ((t.quantumDatum k).param i) n = 0 ↔ t.rootOrder k i ≤ n := by
  induction n with
  | zero => simp [not_le.mpr (t.rootOrder_pos k i)]
  | succ n ih =>
    rw [quantumFactorial_succ, mul_eq_zero, ih, quantumInteger_eq_zero_iff]
    constructor
    · rintro (h|h)
      · exact h.trans (Nat.le_succ n)
      · exact Nat.le_of_dvd (Nat.succ_pos _) h
    · intro h
      rcases h.eq_or_lt with he | hl
      · exact Or.inr (dvd_of_eq he)
      · exact Or.inl (Nat.le_of_lt_succ hl)

/-- The usual formula is valid strictly below the first vanishing factorial. -/
theorem dp_eq_quotient (s : Half) (i : Fin t.rank) (n : ℕ) (hn : n < t.rootOrder k i) :
    dp (t.quantumDatum k) s i n =
      (quantumFactorial ((t.quantumDatum k).param i) n)⁻¹ • dp (t.quantumDatum k) s i 1 ^ n := by
  rw [ordinary_pow, inv_smul_smul₀ (mt (t.quantumFactorial_eq_zero_iff k i n).mp (not_le.mpr hn))]

/-- Ordinary powers of either simple root vector vanish from `ℓᵢ` onwards. -/
theorem root_pow_eq_zero (s : Half) (i : Fin t.rank) (n : ℕ) (hn : t.rootOrder k i ≤ n) :
    dp (t.quantumDatum k) s i 1 ^ n = 0 :=
  ordinary_pow_eq_zero _ _ _ _ ((t.quantumFactorial_eq_zero_iff k i n).mpr hn)

theorem toRestricted_E_pow (i : Fin t.rank) :
    t.toRestricted k (E (t.quantumDatum k) i ^ t.rootOrder k i) = 0 := by
  rw [map_pow, toRestricted, E, fromOrdinary_gen]
  exact t.root_pow_eq_zero k .pos i _ le_rfl

theorem toRestricted_F_pow (i : Fin t.rank) :
    t.toRestricted k (F (t.quantumDatum k) i ^ t.rootOrder k i) = 0 := by
  rw [map_pow, toRestricted, F, fromOrdinary_gen]
  exact t.root_pow_eq_zero k .neg i _ le_rfl

end CatLib.WZW.DynkinType

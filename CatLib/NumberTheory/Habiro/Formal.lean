/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Expansion
public import Mathlib.RingTheory.PowerSeries.Substitution

/-! # Reading integral cyclotomic series at a formal parameter
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing

open Polynomial IdealCompletion

variable {A : Type*} [CommRing A]

variable {e : PowerSeries A} (he : PowerSeries.constantCoeff e = 1)

include he in
theorem hasSubst_sub_one : PowerSeries.HasSubst (e - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [he])

/-- The value of an element of the Habiro ring at a series with constant term `1`. -/
def seriesValue : HabiroRing ℤ →+* PowerSeries A :=
  (PowerSeries.substAlgHom (R := ℤ) (hasSubst_sub_one he)).toRingHom.comp
    (taylor (1 : ℤ) IsOfFinOrder.one)

theorem seriesValue_apply (f : HabiroRing ℤ) :
    seriesValue he f = PowerSeries.subst (e - 1) (taylor (1 : ℤ) IsOfFinOrder.one f) :=
  congrFun (PowerSeries.coe_substAlgHom (R := ℤ) (hasSubst_sub_one he)) _

theorem seriesValue_ofPolynomial (p : ℤ[X]) :
    seriesValue he (ofPolynomial p) = Polynomial.aeval e p := by
  have h : taylor (1 : ℤ) IsOfFinOrder.one (ofPolynomial p) =
      (Polynomial.taylor 1 p : ℤ[X]) := by simp [taylor_ofPolynomial]
  rw [seriesValue_apply, h, PowerSeries.subst_coe (hasSubst_sub_one he), taylor_apply,
    Polynomial.aeval_comp]
  simp

theorem seriesValue_X : seriesValue he (ofPolynomial (X : ℤ[X])) = e := by
  rw [seriesValue_ofPolynomial, aeval_X]

/-- The symbols are read as symbols. -/
theorem seriesValue_qPochhammer (n : ℕ) :
    seriesValue he (qPochhammer (ofPolynomial (X : ℤ[X])) n) = qPochhammer e n := by
  rw [map_qPochhammer, seriesValue_X]

/-- An element that vanishes modulo `(q; q)ₙ` has a value divisible by `t ^ n`. -/
theorem X_pow_dvd_seriesValue {f : HabiroRing ℤ} {n : ℕ} (hf : proj n f = 0) :
    (PowerSeries.X : PowerSeries A) ^ n ∣ seriesValue he f := by
  obtain ⟨w, hw⟩ : (PowerSeries.X : PowerSeries ℤ) ^ n ∣ (taylor (1 : ℤ) IsOfFinOrder.one f) :=
    PowerSeries.X_pow_dvd_iff.2 fun k hk ↦ by
      rw [coeff_taylor_eq IsOfFinOrder.one (show (k + 1) * orderOf (1 : ℤ) ≤ n by simpa using hk)
        (p := 0) (by simpa using hf)]
      simp
  rw [seriesValue_apply, hw, PowerSeries.subst_mul (hasSubst_sub_one he),
    PowerSeries.subst_pow (hasSubst_sub_one he), PowerSeries.subst_X (hasSubst_sub_one he)]
  exact (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp [he])) n).mul_right _

/-- The value of an element is approximated by those of its truncations. -/
theorem X_pow_dvd_seriesValue_sub {f : HabiroRing ℤ} {n : ℕ} {p : ℤ[X]}
    (hp : proj n f = Ideal.Quotient.mk _ p) :
    (PowerSeries.X : PowerSeries A) ^ n ∣ seriesValue he f - Polynomial.aeval e p := by
  rw [← seriesValue_ofPolynomial he, ← map_sub]
  exact X_pow_dvd_seriesValue he (by simp [hp])

/-- The value of a sum `∑ aᵢ (q; q)ᵢ` is approximated by the first terms. -/
theorem X_pow_dvd_seriesValue_series_sub (a : ℕ → HabiroRing ℤ) (n : ℕ) :
    (PowerSeries.X : PowerSeries A) ^ n ∣
      seriesValue he (series a) -
        ∑ i ∈ Finset.range n, seriesValue he (a i) * qPochhammer e i := by
  simp only [← seriesValue_qPochhammer he, ← map_mul, ← map_sum, ← map_sub]
  refine X_pow_dvd_seriesValue he ?_
  simp [proj_series, map_qPochhammer]

/-- The value at a series other than `1` determines the element. -/
theorem seriesValue_injective [IsDomain A] [CharZero A] (hne : e ≠ 1) :
    Function.Injective (seriesValue he) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ taylor_injective (ζ := (1 : ℤ)) IsOfFinOrder.one ?_
  rw [map_zero]
  by_contra hne'
  classical
  have hex : ∃ k, PowerSeries.coeff k (taylor (1 : ℤ) IsOfFinOrder.one f) ≠ 0 := by
    by_contra hall
    exact hne' (PowerSeries.ext fun k ↦ by simpa using not_exists.1 hall k)
  obtain ⟨k₀, hk₀, hlt⟩ : ∃ k, PowerSeries.coeff k (taylor (1 : ℤ) IsOfFinOrder.one f) ≠ 0 ∧
      ∀ j < k, PowerSeries.coeff j (taylor (1 : ℤ) IsOfFinOrder.one f) = 0 :=
    ⟨_, Nat.find_spec hex, fun j hj ↦ not_not.1 (Nat.find_min hex hj)⟩
  obtain ⟨g, hg⟩ := PowerSeries.X_pow_dvd_iff.2 hlt
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by
    have h := hk₀
    rw [hg, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at h
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [seriesValue_apply, hg, PowerSeries.subst_mul (hasSubst_sub_one he),
    PowerSeries.subst_pow (hasSubst_sub_one he), PowerSeries.subst_X (hasSubst_sub_one he),
    mul_eq_zero] at hf
  refine hg0 ?_
  have h := congrArg PowerSeries.constantCoeff
    (hf.resolve_left (pow_ne_zero _ (sub_ne_zero.2 hne)))
  have h0 : PowerSeries.constantCoeff (e - 1) = 0 := by simp [he]
  change MvPowerSeries.constantCoeff (PowerSeries.subst (e - 1) g) = _ at h
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0] at h
  simpa using h

/-- The value at a power is the value after `q ↦ q ^ m`. -/
theorem seriesValue_expand {e' : PowerSeries A} (he' : PowerSeries.constantCoeff e' = 1) {m : ℕ}
    (h : e' = e ^ m) (f : HabiroRing ℤ) :
    seriesValue he (expand m f) = seriesValue he' f := by
  subst h
  ext k
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (proj (k + 1) f)
  have h1 := X_pow_dvd_seriesValue_sub he (proj_expand m hp.symm)
  have h2 := X_pow_dvd_seriesValue_sub he' hp.symm
  rw [Polynomial.expand_aeval] at h1
  have h3 := dvd_sub h1 h2
  rw [sub_sub_sub_cancel_right] at h3
  simpa [sub_eq_zero] using PowerSeries.X_pow_dvd_iff.1 h3 k k.lt_succ_self

end CatLib.HabiroRing

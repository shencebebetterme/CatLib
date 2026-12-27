/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Injectivity
public import CatLib.NumberTheory.Habiro.Laurent
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Integral interpolation and simultaneous cyclotomic expansions
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing

open Polynomial IdealCompletion
open scoped LaurentPolynomial

section Integrality

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ζ : A}

private theorem integral_adjoin_root (hζ : IsOfFinOrder ζ) :
    Algebra.adjoin R {ζ} ≤ integralClosure R A := by
  obtain ⟨n,hn,h⟩ := hζ.exists_pow_eq_one
  exact adjoin_le_integralClosure (IsIntegral.of_pow hn (h ▸ isIntegral_one))

/-- All root values of a unified element are integral over its coefficient ring. -/
theorem isIntegral_eval (hζ : IsOfFinOrder ζ) (x : HabiroRing R) :
    IsIntegral R (eval ζ hζ x) :=
  integral_adjoin_root hζ (eval_mem_adjoin hζ x)

/-- The same assertion holds for every divided derivative. -/
theorem isIntegral_coeff_taylor (hζ : IsOfFinOrder ζ) (x : HabiroRing R) (i : ℕ) :
    IsIntegral R (PowerSeries.coeff i (taylor ζ hζ x)) :=
  integral_adjoin_root hζ (coeff_taylor_mem_adjoin hζ x i)

end Integrality

/-- On any set containing the roots of order divisible by `d`, interpolation
is equivalent to compatible integral polynomial approximations at finite levels.
The latter condition already guarantees uniqueness. -/
theorem existsUnique_eval_iff {d : ℕ} (hd : 0 < d) {S : Set ℂ}
    (hS : ∀ ζ : ℂ, IsOfFinOrder ζ → d ∣ orderOf ζ → ζ ∈ S)
    (u : ℂ → ℂ) :
    (∃! J : HabiroRing ℤ, ∀ ζ ∈ S, ∀ hζ : IsOfFinOrder ζ, eval ζ hζ J = u ζ) ↔
      ∃ P : ℕ → ℤ[X], (∀ i j, i ≤ j → qPochhammer X i ∣ P j - P i) ∧
        ∀ ζ ∈ S, IsOfFinOrder ζ → ∀ n, orderOf ζ ≤ n → aeval ζ (P n) = u ζ := by
  constructor
  · rintro ⟨J,hJ,-⟩
    obtain ⟨P,hP,hc⟩ := exists_coherent J
    refine ⟨P,fun i j hij => Ideal.mem_span_singleton.mp (hc i j hij), ?_⟩
    intro ζ h hζ n hn
    rw [← eval_eq_aeval hζ hn (hP n), hJ ζ h]
  · rintro ⟨P,hc,hP⟩
    let J : HabiroRing ℤ := ofCompatible P fun i j e => Ideal.mem_span_singleton.mpr (hc i j e)
    have hJ : ∀ ζ ∈ S, ∀ hζ : IsOfFinOrder ζ, eval ζ hζ J = u ζ := by
      intro ζ h hζ
      rw [eval_eq_aeval hζ le_rfl (p := P _) (by rfl), hP ζ h hζ _ le_rfl]
    refine ⟨J,hJ,fun x hx => sub_eq_zero.mp <|
      eq_zero_of_forall_eval_eq_zero_of_dvd hd fun ζ hζ hz => ?_⟩
    rw [map_sub, hx ζ (hS ζ hζ hz), hJ ζ (hS ζ hζ hz), sub_self]

/-- Rational expansion at one loses no information. -/
theorem map_taylor_one_injective :
    Function.Injective (fun J : HabiroRing ℤ =>
      PowerSeries.map (Int.castRingHom ℚ) (taylor (1 : ℤ) IsOfFinOrder.one J)) :=
  (PowerSeries.map_injective _ Int.cast_injective).comp (taylor_injective IsOfFinOrder.one)

/-- Two different Laurent presentations simultaneously give the rational
Taylor series and every complex root value. Each finite truncation uses the
same coefficients for both specializations. -/
theorem exists_cyclotomic_expansion (J : HabiroRing ℤ) :
    ∃ (z : (PowerSeries ℚ)ˣ) (a b : ℕ → ℤ[T;T⁻¹]),
      (z : PowerSeries ℚ) = 1 + PowerSeries.X ∧ a ≠ b ∧
      ∀ c : ℕ → ℤ[T;T⁻¹], c = a ∨ c = b →
        (∀ N : ℕ, PowerSeries.X ^ N ∣
          PowerSeries.map (Int.castRingHom ℚ) (taylor (1 : ℤ) IsOfFinOrder.one J) -
            partialSum (Int.castRingHom (PowerSeries ℚ)) z c N) ∧
        ∀ ζ : ℂˣ, ∀ hζ : IsOfFinOrder (ζ : ℂ),
          eval (ζ : ℂ) hζ J = partialSum (Int.castRingHom ℂ) ζ c (orderOf ζ) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_pair_laurentSeries J
  have hu : IsUnit (1 + PowerSeries.X : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine ⟨hu.unit,a,b,hu.unit_spec,hab,fun c hc => ?_⟩
  have he : laurentSeries c = J := by rcases hc with rfl|rfl <;> assumption
  rw [← he]
  constructor
  · intro N
    have hm := map_taylor (Int.castRingHom ℚ).toIntAlgHom IsOfFinOrder.one
      (by simp [IsOfFinOrder.one]) (laurentSeries c)
    simp only [map_one] at hm
    rw [show Int.castRingHom (PowerSeries ℚ) = PowerSeries.C.comp (algebraMap ℤ ℚ) from
      RingHom.ext_int _ _]
    refine (show PowerSeries.map (Int.castRingHom ℚ) _ =
      taylor (1 : ℚ) IsOfFinOrder.one (laurentSeries c) from hm) ▸ ?_
    exact taylor_laurentSeries IsOfFinOrder.one hu.unit (by simp [add_comm]) c N N (by simp)
  · intro ζ hζ
    exact eval_laurentSeries ζ hζ c _ (le_of_eq orderOf_units)

end CatLib.HabiroRing

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:26:42 +08:00
-/
module

public import CatLib.NumberTheory.RankUnits
public import CatLib.NumberTheory.IntegralAway

/-! # The normalized proper S-unit equation

For a number field inside `ℂ`, arithmetic in the ambient field is convenient,
but the unit equation lives in the fixed number field. A denominator bound
on `x` and `x⁻¹` gives a member of Mathlib's `S.unit K` for the finite set
`S` of primes over that denominator.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*,
Theorem 3.19 and the proof of Theorem 3.1.
-/

@[expose] public section
noncomputable section
open IsDedekindDomain NumberField
namespace CatLib

/-- The normalized proper unit equation `∑ᵢ xᵢ = 1`, excluding nonempty
vanishing subsums. This definition works with any multiplicative subgroup. -/
def properUnitSolutions {K : Type*} [Field K] (G : Subgroup Kˣ)
    (I : Type*) [Fintype I] : Set (I → G) :=
  {x | ∑ i, ((x i).val : K) = 1 ∧
    ∀ s : Finset I, s.Nonempty → ∑ i ∈ s, ((x i).val : K) ≠ 0}

/-- If each prime containing `x` contains `y`, then `x ∣ y^m` for some `m`. -/
theorem dvd_pow_of_prime_support {R : Type*} [CommRing R] {x y : R}
    (h : ∀ P : Ideal R, P.IsPrime → x ∈ P → y ∈ P) : ∃ m : ℕ, x ∣ y ^ m := by
  have hy : y ∈ (Ideal.span {x}).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    exact fun P hp => h P hp.2 (hp.1 (Ideal.subset_span (Set.mem_singleton _)))
  simpa only [Ideal.mem_radical_iff,Ideal.mem_span_singleton] using hy

/-- If the prime support of an algebraic integer `z` lies above `N`, then
`z⁻¹` has denominators supported on `N`. -/
theorem inv_mem_integralAway_of_prime_support {z : integralClosure ℤ ℂ} {N : ℕ}
    (nz : (z : ℂ) ≠ 0)
    (h : ∀ P : Ideal (integralClosure ℤ ℂ), P.IsPrime → z ∈ P → (N : integralClosure ℤ ℂ) ∈ P) :
    (z : ℂ)⁻¹ ∈ integralAway N := by
  obtain ⟨m,w,e⟩ := dvd_pow_of_prime_support h
  have eq : (N : ℂ)^m = (z : ℂ) * (w : ℂ) := by
    simpa using congrArg (integralClosure ℤ ℂ).val e
  refine ⟨m,?_⟩
  rw [eq,mul_comm,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  exact w.property

namespace SUnits
variable (K : IntermediateField ℚ ℂ) [NumberField K] (N : ℕ)

/-- The prime ideals of `𝓞 K` lying over prime divisors of `N`. -/
def primesOver : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | (N : 𝓞 K) ∈ v.asIdeal}

/-- For `N ≠ 0`, its finite places form a finite set. -/
theorem primesOver_finite (hn : 0 < N) : (primesOver K N).Finite := by
  have nz : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Submodule.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne'
  simpa only [primesOver,Ideal.dvd_span_singleton] using Ideal.finite_factors nz

/-- Integral away from `N` implies integral at each finite place outside `S`. -/
theorem valuation_le_of_mem {x : K} (h : (x : ℂ) ∈ integralAway N)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ primesOver K N) : v.valuation K x ≤ 1 := by
  obtain ⟨m,h⟩ := h
  have i : IsIntegral ℤ ((N : K) ^ m * x) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    simpa using h
  let y : 𝓞 K := ⟨_,i⟩
  have val : v.valuation K ((N : K)^m * x) ≤ 1 := v.valuation_le_one y
  have n : v.valuation K (N : K) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K),HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact hv
  rwa [map_mul,map_pow,n,one_pow,one_mul] at val

/-- A coefficient in `K` with `x,x⁻¹` integral away from `N` lifts to an
actual `S`-unit. Its image in `ℂ` is the original coefficient. -/
theorem exists_of_mem {x : ℂ} (hx : x ∈ K) (nz : x ≠ 0)
    (h : x ∈ integralAway N) (hi : x⁻¹ ∈ integralAway N) :
    ∃ u : (primesOver K N).unit K, ((u.val.val : K) : ℂ) = x := by
  let z : K := ⟨x,hx⟩
  have ne : z ≠ 0 := fun eq => nz (congrArg K.val eq)
  refine ⟨⟨Units.mk0 z ne,?_⟩,rfl⟩
  intro v hv
  have b := valuation_le_of_mem K N (x := z) h hv
  have c := valuation_le_of_mem K N (x := z⁻¹) hi hv
  change v.valuation K z = 1
  apply eq_one_of_one_le_mul_left b c
  rw [← map_mul,mul_inv_cancel₀ ne,map_one]

/-- A positive real row summing to one, with entries and inverses integral
away from `N`, is a proper solution of the `S`-unit equation in `K`. -/
theorem of_positive_row {I : Type*} [Fintype I] (w : I → ℝ)
    (positive : ∀ i, 0 < w i) (sum : ∑ i, w i = 1)
    (mem : ∀ i, (w i : ℂ) ∈ K) (h : ∀ i, (w i : ℂ) ∈ integralAway N)
    (hi : ∀ i, (w i : ℂ)⁻¹ ∈ integralAway N) :
    ∃ u ∈ properUnitSolutions ((primesOver K N).unit K) I,
      ∀ i, ((u i).val.val : ℂ) = w i := by
  choose u hu using fun i => exists_of_mem K N (mem i)
    (Complex.ofReal_ne_zero.mpr (positive i).ne') (h i) (hi i)
  change ∀ i, K.val ((u i).val : K) = w i at hu
  refine ⟨u,⟨?_,?_⟩,hu⟩
  · have inj : Function.Injective K.val := K.val.injective
    apply inj
    simp only [map_sum,map_one,hu,← Complex.ofReal_sum,sum,
      Complex.ofReal_one]
  · intro s hs eq
    have pos := Finset.sum_pos (fun i (_ : i ∈ s) => positive i) hs
    have bad : ((∑ i ∈ s, w i : ℝ) : ℂ) = 0 := by
      simpa only [map_sum,map_zero,hu,Complex.ofReal_sum]
        using congrArg K.val eq
    exact (Complex.ofReal_ne_zero.mpr pos.ne') bad

end SUnits
end CatLib

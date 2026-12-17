/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:27:50 +08:00
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Noetherian.Defs

/-! # The support step for localized Hochschild differentials

In the proof of Proposition 3.1 of Hexagon 2612.01644v2 local surjectivity outside a closed
locus forces a power of its defining ideal to annihilate the cokernel.
It suffices to test maximal ideals because the coefficient ring is
Jacobson. The source of the differential need not be finitely generated.
-/

public section
namespace CatLib.Frobenius.Hochschild

variable {R M N : Type*} [CommRing R] [IsJacobsonRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (a : Ideal R)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], ¬ a ≤ m →
      Function.Surjective (LocalizedModule.map m.primeCompl f))

include hloc

/-- Over a Jacobson ring the closed-point test puts the ideal inside
the radical of the cokernel annihilator. -/
theorem le_radical_annihilator_coker [Module.Finite R (N ⧸ LinearMap.range f)] :
    a ≤ (Module.annihilator R (N ⧸ LinearMap.range f)).radical := by
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson]
  apply le_sInf
  rintro m ⟨hm, hmax⟩
  by_contra h
  let p : PrimeSpectrum R := ⟨m, hmax.isPrime⟩
  have hmem : p ∈ Module.support R (N ⧸ LinearMap.range f) :=
    Module.mem_support_iff_of_finite.mpr hm
  apply (Module.notMem_support_iff.mpr ?_) hmem
  exact (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker m.primeCompl f).mp
    (hloc m h)

/-- Finiteness of the ideal and of the cokernel already suffice. -/
theorem exists_power_smul_mem_range_of_fg [Module.Finite R (N ⧸ LinearMap.range f)]
    (ha : a.FG) :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ y : N, r • y ∈ LinearMap.range f := by
  obtain ⟨h, hh⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (le_radical_annihilator_coker f a hloc) ha
  refine ⟨h, fun r hr y => ?_⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (Module.mem_annihilator.mp (hh hr) (Submodule.Quotient.mk y))

/-- A single exponent works for every element of the target. -/
theorem exists_power_smul_mem_range [IsNoetherianRing R] [Module.Finite R N] :
    ∃ h : ℕ, ∀ r ∈ a ^ h, ∀ y : N, r • y ∈ LinearMap.range f :=
  exists_power_smul_mem_range_of_fg f a hloc a.fg_of_isNoetherianRing

end CatLib.Frobenius.Hochschild

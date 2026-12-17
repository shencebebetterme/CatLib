/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:58:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterField
public import CatLib.NumberTheory.IntegralPowerSums
public import CatLib.NumberTheory.RankUnitEquation

/-! # Finitely many denominator tests for a character

Outside the primes above one positive integer all character values
are integral. At each of the remaining primes a multiplier for the
traces of powers may depend on the prime and the group element.
The moment criterion removes all these multipliers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open NumberField IsDedekindDomain Module
open scoped Classical

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

/-- One number field and one set of allowed denominators for all traces. -/
structure TraceField where
  K : IntermediateField ℚ ℂ
  nf : NumberField K
  d : ℕ
  pos : 0 < d
  mem : ∀ g, LinearMap.trace ℂ V (ρ g) ∈ K
  away : ∀ g, LinearMap.trace ℂ V (ρ g) ∈ integralAway d

theorem traceField_nonempty [Group.FG G] [ρ.IsSemisimpleRepresentation]
    (alg : ∀ g, IsAlgebraic ℚ (LinearMap.trace ℂ V (ρ g))) : Nonempty (TraceField ρ) := by
  obtain ⟨K,nf,d,hd,h⟩ := Constituent.character_denominators ρ alg
  exact ⟨⟨K,nf,d,hd,fun g => (h g).1,fun g => (h g).2⟩⟩

theorem trace_of_multiple (T : End ℂ V) (c : ℂ) (ne : c ≠ 0)
    (int : ∀ m : ℕ, IsIntegral ℤ (c * LinearMap.trace ℂ V (T^m))) :
    IsIntegral ℤ (LinearMap.trace ℂ V T) := by
  suffices ∀ x, T.HasEigenvalue x → IsIntegral ℤ x by
    simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues T this 1
  intro x hx
  have hfin : {μ | T.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep T.independent_maxGenEigenspace
  have hm : T.maxGenEigenspace x ≠ ⊥ := hx.le le_top
  apply isIntegral_of_integral_moments hfin.toFinset
    (fun μ => c * (finrank ℂ (T.maxGenEigenspace μ) : ℂ)) _ (hfin.mem_toFinset.mpr hm)
  · exact mul_ne_zero ne (Nat.cast_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hm))
  intro n
  simpa only [trace_pow_eq_sum_maxGenEigenspace T,Finset.mul_sum,mul_assoc] using int n

namespace TraceField
variable {ρ} (F : TraceField ρ)
attribute [local instance] nf

def value (g : G) : F.K := ⟨_,F.mem g⟩

def primes := SUnits.primesOver F.K F.d

omit [FiniteDimensional ℂ V] in
theorem finite : F.primes.Finite := SUnits.primesOver_finite _ _ F.pos

omit [FiniteDimensional ℂ V] in
theorem outside (g : G) (v : HeightOneSpectrum (𝓞 F.K)) (h : v ∉ F.primes) :
    v.valuation F.K (F.value g) ≤ 1 :=
  SUnits.valuation_le_of_mem _ _ (F.away g) h

def BoundedAt (g : G) (v : HeightOneSpectrum (𝓞 F.K)) : Prop :=
  ∃ a : 𝓞 F.K, a ≠ 0 ∧ ∀ m : ℕ, v.valuation F.K ((a : F.K) * F.value (g^m)) ≤ 1

omit [FiniteDimensional ℂ V] in
theorem bounded_of_integral {g : G}
    (h : ∀ m : ℕ, IsIntegral ℤ (LinearMap.trace ℂ V (ρ (g^m)))) (v : HeightOneSpectrum (𝓞 F.K)) :
    F.BoundedAt g v := by
  refine ⟨1,one_ne_zero,fun m => ?_⟩
  have i : IsIntegral ℤ (F.value (g^m)) := (isIntegral_algebraMap_iff (B := ℂ)).mp (h m)
  rw [show ((1 : 𝓞 F.K) : F.K) = 1 from rfl,one_mul]
  exact v.valuation_le_one (⟨_,i⟩ : 𝓞 F.K)

theorem integral_of_bounded (g : G) (h : ∀ v ∈ F.primes, F.BoundedAt g v) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ g)) := by
  let := F.finite.to_subtype
  let := Fintype.ofFinite F.primes
  choose a ha hval using fun v : F.primes => h v.val v.property
  let c := ∏ v, a v
  have nz : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have ne : (c : F.K) ≠ 0 := fun z => nz (Subtype.ext z)
  apply trace_of_multiple _ (c : F.K) (by exact_mod_cast ne)
  intro m
  have mem : (c : F.K) * F.value (g^m) ∈ (algebraMap (𝓞 F.K) F.K).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    by_cases e : v ∈ F.primes
    · let p : F.primes := ⟨v,e⟩
      obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ p)
      change c = a p * b at hb
      rw [hb,show ((a p * b : 𝓞 F.K) : F.K) = (a p : F.K) * b from rfl,
        mul_comm (a p : F.K),mul_assoc,map_mul]
      exact mul_le_one' (v.valuation_le_one b) (hval p m)
    rw [map_mul]
    exact mul_le_one' (v.valuation_le_one c) (F.outside _ v e)
  obtain ⟨y,hy⟩ := mem
  have int : IsIntegral ℤ ((c : F.K) * F.value (g^m)) := hy ▸ y.isIntegral_coe
  have u := (isIntegral_algebraMap_iff (B := ℂ)).mpr int
  rw [map_mul] at u
  rw [← map_pow]
  exact u

end TraceField
end CatLib.Frobenius.External

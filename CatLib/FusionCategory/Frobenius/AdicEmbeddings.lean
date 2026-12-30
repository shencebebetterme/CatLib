/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:24:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterCounting
public import CatLib.FusionCategory.Frobenius.PadicCoefficients
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Normal.Closure

/-! # Realizing the exceptional primes in p-adic coefficients

Adapted from the norm and prime arguments of constantterm/gln, commit
9924a353b78b2920c20fdf585ae0e302d6206451, in GaussianModel/SteinbergRankThree/
Shimura/DecompositionGroups/CompatiblePrimes.lean (Apache 2.0, see LICENSES/gln).
We use a finite normal closure and descend the test to the trace field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open NumberField IsDedekindDomain
open scoped Pointwise

variable {K E : Type} [Field K] [Field E] {p : ℕ} [hp : Fact p.Prime]

theorem norm_integral (j : K →+* PadicAlgCl p) {x : K} (hx : IsIntegral ℤ x) :
    ‖j x‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).isIntegral_iff_v_le_one.1
    (hx.map j.toIntAlgHom).tower_top

private theorem realize [NumberField E] [IsGalois ℚ E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (m : (p : 𝓞 E) ∈ P) :
    ∃ j : E →+* PadicAlgCl p, ∀ a : 𝓞 E, a ∈ P ↔ ‖j a‖ < 1 := by
  let e := (IsAlgClosed.lift (R := ℚ) (S := E) (M := PadicAlgCl p)).toRingHom
  let Q : Ideal (𝓞 E) :=
    { carrier := {a | ‖e a‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} h k => by
        simpa using (IsUltrametricDist.norm_add_le_max (e a) (e b)).trans_lt (max_lt h k)
      smul_mem' := fun a b h => by
        simpa using! (mul_le_of_le_one_left (norm_nonneg _) (norm_integral e a.2)).trans_lt h }
  have mem a : a ∈ Q ↔ ‖e a‖ < 1 := .rfl
  have hQ : Q.IsPrime := ⟨by simp [Ideal.eq_top_iff_one, mem], fun {a b} h => by
    contrapose! h
    simp only [mem, not_lt] at h ⊢
    simpa using one_le_mul_of_one_le_of_one_le h.1 h.2⟩
  have pp := Nat.prime_iff_prime_int.mp hp.out
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hQ.ne_top pp).mpr ((mem _).mpr (by simpa using padic_small p))
  have : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' pp).mpr (by simpa using m)
  obtain ⟨g,rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p : ℤ)}) Q P (E ≃ₐ[ℚ] E)
  exact ⟨e.comp g⁻¹.toRingEquiv.toRingHom,fun a => Ideal.mem_pointwise_smul_iff_inv_smul_mem⟩

variable [NumberField K]

omit [NumberField K] in
theorem rational_prime (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  obtain ⟨z,hz⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ v.asIdeal)
  rw [Ideal.submodule_span_eq] at hz
  have hn : z ≠ 0 := fun e => Ideal.under_ne_bot ℤ v.ne_bot
    (by rw [hz,e,Ideal.span_singleton_eq_bot])
  have hp := (Ideal.span_singleton_prime hn).mp (hz ▸ Ideal.IsPrime.under ℤ v.asIdeal)
  refine ⟨z.natAbs,Int.prime_iff_natAbs_prime.mp hp,?_⟩
  have hm : (z.natAbs : ℤ) ∈ Ideal.under ℤ v.asIdeal := by
    rw [hz,← Int.span_natAbs z]
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa using (Ideal.mem_of_liesOver v.asIdeal (Ideal.under ℤ v.asIdeal) _).mp hm

private theorem descend (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E]
    (v : HeightOneSpectrum (𝓞 K)) (m : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ j : K →+* PadicAlgCl p, ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ ‖j a‖ < 1 := by
  obtain ⟨P,_,_⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hm : (p : 𝓞 E) ∈ P := by
    simpa only [map_natCast] using (Ideal.mem_of_liesOver P v.asIdeal _).mp m
  obtain ⟨j,hj⟩ := realize P hm
  exact ⟨j.comp (algebraMap K E),fun a => (Ideal.mem_of_liesOver P v.asIdeal a).trans (hj _)⟩

theorem realize_prime (K : IntermediateField ℚ ℂ) [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (m : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ ι : ℂ ≃+* PadicAlgCl p, ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ ‖ι (a : K).val‖ < 1 := by
  let E := IntermediateField.normalClosure ℚ K ℂ
  have : NumberField E := {}
  have hn : IsNormalClosure ℚ K E :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance,hn.normal⟩
  let := (IntermediateField.inclusion K.le_normalClosure).toRingHom.toAlgebra
  obtain ⟨j,hj⟩ := descend E v m
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨ι,hι⟩ := padic_extend K.val.toRingHom j
  exact ⟨ι,fun a => (hj a).trans (by rw [← hι]; rfl)⟩

theorem valuation_iff_norm (v : HeightOneSpectrum (𝓞 K)) (j : K →+* PadicAlgCl p)
    (h : ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ ‖j a‖ < 1) (x : K) :
    v.valuation K x ≤ 1 ↔ ‖j x‖ ≤ 1 := by
  have unit (d : 𝓞 K) (hd : d ∉ v.asIdeal) : ‖j (algebraMap (𝓞 K) K d)‖ = 1 :=
    le_antisymm (norm_integral j d.2) (not_lt.mp (mt (h d).mpr hd))
  constructor
  · intro hv
    obtain ⟨n,d,e⟩ := v.exists_primeCompl_mul_eq_of_integer x hv
    rw [← mul_one ‖j x‖, ← unit d d.prop, ← norm_mul, ← map_mul, e, unit d d.prop]
    exact norm_integral j n.2
  intro hj
  obtain ⟨n,d,e|e⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  · rw [← mul_one (v.valuation K x), ← (v.valuation_eq_one_iff_notMem (K := K)).mpr
      (show d.val ∉ v.asIdeal from d.prop), ← map_mul, e,
      (v.valuation_eq_one_iff_notMem (K := K)).mpr (show d.val ∉ v.asIdeal from d.prop)]
    exact v.valuation_le_one (K := K) n
  have hn : n ∉ v.asIdeal := by
    intro hm
    have lt := (mul_le_of_le_one_left (norm_nonneg _) hj).trans_lt ((h n).mp hm)
    rw [← norm_mul, ← map_mul, RingOfIntegers.coe_eq_algebraMap, e, unit _ d.prop] at lt
    exact (lt_irrefl 1) lt
  rw [← mul_one (v.valuation K x), ← (v.valuation_eq_one_iff_notMem (K := K)).mpr hn,
    ← map_mul,e,(v.valuation_eq_one_iff_notMem (K := K)).mpr hn]
  exact v.valuation_le_one (K := K) _

attribute [local instance] TraceField.nf

/-- Every finite place of the trace field is induced by an isomorphism
of the *full* coefficient fields. The rational prime can be prescribed. -/
theorem above_prime {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ G V} (F : TraceField σ)
    (v : HeightOneSpectrum (𝓞 F.K)) (m : (p : 𝓞 F.K) ∈ v.asIdeal) :
    ∃ ι : ℂ ≃+* PadicAlgCl p, Above F v ι.toRingHom ∧
      ∀ x : F.K, v.valuation F.K x ≤ 1 ↔ ‖ι x.val‖ ≤ 1 := by
  obtain ⟨ι,hι⟩ := realize_prime F.K v m
  have hv := valuation_iff_norm v (ι.toRingHom.comp F.K.val.toRingHom) hι
  exact ⟨ι,⟨⟨p,hp.out.pos,padic_small p⟩,fun x => (hv x).mpr⟩,hv⟩

theorem exists_above {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ G V} (F : TraceField σ) (v : HeightOneSpectrum (𝓞 F.K)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℂ ≃+* PadicAlgCl p), Above F v ι.toRingHom := by
  obtain ⟨p,hp,m⟩ := rational_prime v
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι,h,_⟩ := above_prime F v m
  exact ⟨p,‹Fact p.Prime›,ι,h⟩

end CatLib.Frobenius.External.Companion

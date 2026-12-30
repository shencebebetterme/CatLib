/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:30:17 +08:00
-/
import integrations.gln.Euler
import AnabelianGeometry.Foundations.Assembly.FunctionalEquation.Part04
import AnabelianGeometry.Foundations.LFunctions.ArtinInduction.AdditiveCharacterUniformizers

/-! # The curve complexity bound from genus and punctures

Apply the Hecke calculation to the trivial character. When a closed
point is removed, its reciprocal local polynomial contributes as many
zeros as the degree of the point. The finite sum calculation adapts
LocalFactorRoots.full in GaloisRepresentations/Weights/LocalFactorRoots.lean
in constantterm/gln (Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots FunctionFieldLFunctionRoots Classical

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l p f t : ℕ} [Fact l.Prime] {S : Finset (P ka K)}

omit [Finite ka] in
private theorem cut_sum (hB : IsFunctionFieldCharPrimeToEll l p ka K)
    (q : Nat.card ka = p^f) (S : Finset (P ka K)) (Y : Sat ka K (PadicAlgCl l))
    (h : ∀ v, 0 ∉ Y v) (n : ℕ) (hn : 1 ≤ n) :
    Y.sn ∅ n = Y.sn (B2.sS S) n + psm (DD S Y) n := by
  have F := finite_places_deg_dvd₃ hB q hn
  rw [snf F, snf F, psD hB S h, ← Finset.sum_filter]
  convert (Finset.sum_filter_not_add_sum_filter F.toFinset
    (fun x : P ka K => x.1 ∈ B2.sS S)
    fun x => (x.deg : PadicAlgCl l) * psm (Y x) (n / x.deg)).symm using 2
  · ext; simp
  · congr
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, mS, Set.Finite.mem_toFinset, and_comm]
  rfl

omit [Finite ka] in
private theorem constant_sum (π : B.HPlace ka K → Kˣ) (n : ℕ) :
    Sat.sn (ka := ka) (K := K) (fun _ => ({1} : Multiset (PadicAlgCl l))) ∅ n =
      tS π ∅ (fun _ => (1 : PadicAlgCl l)) 1 n := by
  unfold Sat.sn tS
  refine finsum_congr fun x => finsum_congr_Prop (by simp) fun _ => ?_
  simp [psm]

theorem ZetaBound.of_genus (wd : WeilDifferentialExists) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0)
    (bound : ∀ g : ℤ, B.IsGenus ka K g → 2*g - 2 + (∑ v ∈ S, (v.deg : ℤ)) ≤ t) :
    ZetaBound ka K l (B2.sS S) t := by
  obtain ⟨p,f,hB,q⟩ := exists_bs_and_card_eq_pow hK hl
  have : CharP ka p := hB.2.2.2.1
  obtain ⟨g,D,ω,ψ,π,env⟩ := artEnv_of wd l ka K hK
  have d1' := existsDivisorDegreeOne_of base_holds
  have fin := functionFieldDivisorFiniteness_holds
  have zeta := zetaRationalityFunctionalEquation_of d1' base_holds fin
  have euler := eulerProduct_over_places_of_logDeriv eul_holds
  have unit : IsHecke (ka := ka) (K := K) ∅ (1 : Ide ka K →* (PadicAlgCl l)ˣ) :=
    ⟨⟨1,one_pos,by simp⟩,fun _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨Z,Q,sums,norms,card,_⟩ :=
    exists_powerSum_sub_of_trivial_on_degree_zero zeta d1' euler fin l p hB.1 hB.2.1
      ka K g D ω ψ π env ∅ 1 unit (fun _ _ _ _ => rfl)
  have conductor : HeckeConductorPlaces (∅ : Finset (P ka K))
      (1 : Ide ka K →* (PadicAlgCl l)ˣ) = ∅ := by simp [HeckeConductorPlaces]
  rw [conductor] at sums
  rw [cC,conductor,fD,Finset.sum_empty,divisor_deg_zero₄,add_zero] at card
  have nz : (0 : PadicAlgCl l) ∉ Z + Q := fun h => by
    simpa using norms 0 h
  rw [Multiset.mem_add, not_or] at nz
  let Y : Sat ka K (PadicAlgCl l) := fun _ => {1}
  have hy (v) : 0 ∉ Y v := by simp [Y]
  refine ⟨Z + DD S Y,Q,nz.2,⟨?_,?_⟩,?_⟩
  · rw [Multiset.mem_add,not_or]
    exact ⟨nz.1,nzD hB hy⟩
  · intro n hn
    have eq : Y.sn ∅ n = psm Q n - psm Z n :=
      (constant_sum π n).trans (sums n hn).1
    rw [cut_sum hB q S Y hy n hn] at eq
    rw [psm_add_eq]
    linear_combination eq
  have c : (DD S Y).card = ∑ v ∈ S, v.deg := by
    rw [LocalFactorRoots.DD,Multiset.card_sum]
    exact Finset.sum_congr rfl fun v _ =>
      (card_rootMultiset (d1 hB v)).trans (by simp [Y])
  rw [Multiset.card_add,c]
  zify
  have b := bound g env.2.1.1
  linarith

end CatLib.Frobenius.Gln

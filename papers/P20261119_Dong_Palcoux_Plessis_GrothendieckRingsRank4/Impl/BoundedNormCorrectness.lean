/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.BoundedNormSearch
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CodegreeConstraints

/-! # Entering the strengthened norm search from a spherical cover -/

@[expose] public section

namespace Papers.Rank4

open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization Polynomial
open scoped Polynomial

private theorem strengthenedNormTest_of_factor (R S : Coefficients)
    (g : ℤ[X]) (hg : g.Monic) (deg : 0 < g.natDegree) (div : g ∣ S.polynomial)
    (roots : ∀ y : ℂ, aeval y (R.polynomial*S.polynomial) = 0 → 0 < y.re ∧ y.im = 0)
    (trace : (g.coeff 0).natAbs ∣ (-g.nextCoeff).natAbs ^ g.natDegree)
    (norm : ∀ f : ℤ[X], f.Monic → f ∣ R.polynomial*S.polynomial →
      (f.coeff 0).natAbs^g.natDegree ∣ (g.coeff 0).natAbs^f.natDegree) :
    strengthenedNormTest R S = true := by
  let key : NormKey := (g.natDegree,(g.coeff 0).natAbs)
  have positive (z : ℂ) (hz : aeval z S.polynomial = 0) :=
    (roots z (by rw [map_mul,hz,mul_zero])).1
  have mem : key ∈ divisorKeys S := divisorKeys_complete hg deg div positive
  obtain ⟨lo,hi,whole⟩ := divisor_trace_bounds hg deg div positive
  have tr : traceNormTest S key = true := by
    dsimp only [traceNormTest,key]
    split_ifs with four
    · exact decide_eq_true (whole four ▸ trace)
    · exact List.any_eq_true.mpr ⟨-g.nextCoeff,traceDomain_contains S _ lo.le hi,decide_eq_true ⟨lo,trace⟩⟩
  have tested (q : Coefficients) (d : q.polynomial ∣ R.polynomial*S.polynomial)
      (k : NormKey) (mk : k ∈ divisorKeys q) : k.2^key.1 ∣ key.2^k.1 := by
    obtain ⟨f,hf,df,degree,constant⟩ := divisorKeys_sound mk
    rw [← constant,← degree]
    exact norm f hf (df.trans d)
  apply List.any_eq_true.mpr
  refine ⟨key,mem,Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun k hk => decide_eq_true ?_),tr⟩⟩
  rcases List.mem_append.mp hk with h|h
  · exact tested R (dvd_mul_right _ _) k h
  · exact tested S (dvd_mul_left _ _) k h

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem actual_strengthenedNormTest (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) :
    strengthenedNormTest (coefficients (Parameters.read (ordinaryTensor e)).casimir)
      (coefficients (Parameters.read (signedTensor sd e)).casimir) = true := by
  let n := Parameters.read (ordinaryTensor e)
  let p := Parameters.read (signedTensor sd e)
  obtain ⟨g,hg,deg,div,roots,trace,norm⟩ := actual_casimir_norm_factor sd e hu
  apply strengthenedNormTest_of_factor (coefficients n.casimir) (coefficients p.casimir) g hg deg
  · rwa [coefficients_polynomial]
  · simpa only [coefficients_polynomial] using roots
  · exact trace
  · simpa only [coefficients_polynomial] using norm

/-- Any strict lift from the bounded ordinary census that satisfies the
stronger norm condition belongs to the 41-row descent. -/
theorem bounded_candidate_mem {n : Parameters} {q : Coefficients}
    (hn : n ∈ ordinaryCensus 31 1000) (hq : q ∈ signedPolynomials n)
    (test : strengthenedNormTest (coefficients n.casimir) q = true) : n ∈ ordinaryFieldCandidates := by
  have checked := List.all_eq_true.mp bounded_norm_census n hn
  rcases Bool.or_eq_true_iff.mp checked with member|rejected
  · exact of_decide_eq_true member
  · have no := List.all_eq_true.mp rejected q hq
    simp [test] at no

end Papers.Rank4

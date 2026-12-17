/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SignedFactorCandidates
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CodegreeConstraints

/-! # The actual signed minimal polynomial passes the rank-four factor test -/
@[expose] public section
noncomputable section
namespace Papers.Rank4
open CategoryTheory Polynomial CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- The finite test is exactly Ostrik's coefficient predicate. -/
theorem Factor.dNumber_iff_ostrik (F : Factor) :
    F.dNumber=true ↔ OstrikCoefficientCriterion F.polynomial := by
  rw [F.dNumber_iff_coeff_dvd]
  exact ⟨fun h i _ hi => h i hi,fun h i hi => by
    cases i with
    | zero => simp
    | succ i => exact h _ (Nat.succ_pos _) hi⟩

/-- A nonconstant monic divisor of a positive-rooted quartic survives precisely
when its coefficients satisfy every divisibility in Ostrik's criterion. -/
theorem signedDNumberCandidates_iff {q : Coefficients} {p : ℤ[X]}
    (roots : ∀ z : ℂ,aeval z q.polynomial=0 → 0<z.re) :
    (∃ F ∈ signedDNumberCandidates q,F.polynomial=p) ↔
      p.Monic ∧ 0<p.natDegree ∧ p ∣ q.polynomial ∧ OstrikCoefficientCriterion p := by
  constructor
  · rintro ⟨F,mem,rfl⟩
    obtain ⟨div,criterion⟩ := List.mem_filter.mp mem
    refine ⟨F.monic,?_,signedFactorCandidates_sound div,F.dNumber_iff_ostrik.mp criterion⟩
    rw [F.natDegree]
    cases F <;> simp [Factor.degree]
  · rintro ⟨mon,pos,div,criterion⟩
    obtain ⟨F,mem,rfl⟩ := signedFactorCandidates_complete mon pos div roots
    exact ⟨F,List.mem_filter.mpr ⟨mem,F.dNumber_iff_ostrik.mpr criterion⟩,rfl⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In any self-dual rank-four category, the minimal polynomial of the actual
signed global dimension occurs in the executable list of accepted factors. -/
theorem actual_signedDNumberCandidate (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) :
    ∃ F ∈ signedDNumberCandidates (coefficients (Parameters.read (signedTensor sd e)).casimir),
      F.polynomial=minpoly ℤ (signedSquaredDimension sd) := by
  obtain ⟨mon,pos,div,roots,criterion,_⟩ := actual_casimir_ostrik_factor sd e hu
  apply (signedDNumberCandidates_iff _).mpr
  · exact ⟨mon,pos,by rwa [coefficients_polynomial],criterion⟩
  · intro z hz
    rw [coefficients_polynomial] at hz
    exact (roots _ (by rw [map_mul,hz,mul_zero])).1

end Papers.Rank4

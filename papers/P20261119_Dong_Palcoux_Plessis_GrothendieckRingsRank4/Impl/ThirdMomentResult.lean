/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ThirdMomentTest
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCensusArithmetic

/-! # Third-moment exclusions in the primitive rank-four census -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

private def thirdCertificate (P : Parameters) : Bool :=
  let q := coefficients (gramEntries P)
  (censusFactors q).all fun h => !(quarticNorm q h && passesThirdMoment P q h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem thirdCertificate_checked :
    (localInductionRows ++ quadraticFamilyRows.tail).all thirdCertificate = true := by
  rw [List.all_append,Bool.and_eq_true_iff]
  constructor
  · refine check_parts 12 ?_ (check_parts 5 ?_ (check_parts 8 ?_ (check_parts 6 ?_ ?_)))
    all_goals decide +kernel
  · refine check_parts 6 ?_ ?_ <;> decide +kernel

/-- The 36 local-induction tuples and the nine quadratic tuples with
parameter at least three all violate the scalar third-moment test. -/
theorem third_moment_computation :
    (localInductionRows ++ quadraticFamilyRows.tail).all (fun P => !thirdMomentTest P)=true := by
  apply List.all_eq_true.mpr
  intro P mem
  have checked := List.all_eq_true.mp thirdCertificate_checked P mem
  rw [thirdCertificate,gramEntries_eq] at checked
  simp only [Bool.not_eq_true',← Bool.not_eq_true]
  intro hit
  obtain ⟨h,member,pass⟩ := List.any_eq_true.mp hit
  have neg := List.all_eq_true.mp checked h (mem_censusFactors.mpr member)
  obtain ⟨norm,moment⟩ := Bool.and_eq_true_iff.mp pass
  rw [quarticNorm_of_passes norm,moment] at neg
  contradiction

/-- All 45 exclusions apply to categories with a spherical pivot and
self-dual simples in the canonical numbering of the ordinary census. -/
theorem excluded_by_third_moment {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    Parameters.read (ordinaryTensor e) ∉ localInductionRows ++ quadraticFamilyRows.tail := by
  intro mem
  have computed := List.all_eq_true.mp third_moment_computation _ mem
  rw [category_thirdMomentTest sd e hu p hs] at computed
  contradiction

end Papers.Rank4

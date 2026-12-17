/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ThirdMomentTest
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ThirdMomentTest
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCandidates

/-! # Third-moment exclusions in the primitive rank-four census -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- The 36 local-induction tuples and the nine quadratic tuples with
parameter at least three all violate the scalar third-moment test. -/
theorem third_moment_computation :
    (localInductionRows ++ quadraticFamilyRows.tail).all (fun P => !thirdMomentTest P)=true := by
  native_decide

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

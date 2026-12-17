/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.NonSelfDualClassification
public import CatLib.Classification.RankFour.ExceptionalPivotalCategory
public import CatLib.Classification.RankFour.DimensionCutoff
public import CatLib.Models.RankFour.Dimensions

/-! # The dimension and coefficient bounds preceding the rank-four census -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- Theorem 5.1 of v2. The self-dual case uses the categorical dimension
bound before the pivotal search. The six dual-pair tables already have
explicit spectral bounds. -/
theorem rank_four_uniform_bounds {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C)=4) :
    fusionGlobalFPDim (C:=C) ℂ < 3600 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 59 := by
  classical
  let e := (Fintype.equivFinOfCardEq rank).symm
  let t := categoryTable ℂ e
  have dim : t.globalFPDim=fusionGlobalFPDim (C:=C) ℂ := categoryTable_globalFPDim ℂ e
  have cut : fusionGlobalFPDim (C:=C) ℂ < 3600 := by
    by_cases sd : SelfDualSimples C
    · obtain ⟨p,hs⟩ := spherical_of_rank_four rank
      exact selfDual_globalFPDim_lt_3600 sd rank p hs
    obtain ⟨m,_,rep,_⟩ := classification_of_nonselfdual rank sd
    have iso := ((m.represents_iff e).mp rep).globalFPDim_eq
    rw [←dim,←iso]
    have upper := m.spectral_dimension_bound.1
    linarith only [upper,show Real.sqrt 3 < 2 by norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ)<2)]]
  refine ⟨cut,fun X Y Z => ?_⟩
  obtain ⟨i,rfl⟩ := e.surjective X
  obtain ⟨j,rfl⟩ := e.surjective Y
  obtain ⟨k,rfl⟩ := e.surjective Z
  change t i j k ≤ 59
  have sq : (t.fpDim i)^2 ≤ t.globalFPDim :=
    Finset.single_le_sum (f:=fun l => (t.fpDim l)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have le := (categoryTable_laws ℂ e).coefficient_le_fpDim i j k
  change (t i j k : ℝ) ≤ t.fpDim i at le
  by_contra! bad
  have cast : (60 : ℝ) ≤ t i j k := by exact_mod_cast bad
  nlinarith only [sq,dim.trans_lt cut,le,cast,sq_nonneg (t.fpDim i-60)]

end Papers.Rank4

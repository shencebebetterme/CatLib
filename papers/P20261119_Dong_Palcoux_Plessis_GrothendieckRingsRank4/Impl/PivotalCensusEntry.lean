/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CensusEntry
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinarySquares
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalSearchCorrectness
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryCodegreeSieve
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Sphericality
public import CatLib.Classification.RankFour.ExceptionalPivotalCategory

/-! # Necessary arithmetic conditions on the pivotal census below 3600 -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The primitive self-dual branch enters the coefficient box 0,…,59.
An isolated nonunit square necessarily has the Fibonacci coefficient. -/
theorem pivotal_census_entry (sd : SelfDualSimples C)
    (noninv : ∀ i : SimpleClass C, i≠fusionUnitClass ℂ → ¬IsTensorInvertible i.rep)
    (base : Fin 4 ≃ SimpleClass C) (unit : base 0=fusionUnitClass ℂ)
    (cut : fusionGlobalFPDim (C:=C) ℂ < 3600) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0=fusionUnitClass ℂ ∧
      let p := Parameters.read (ordinaryTensor e)
      p ∈ ordinaryCensus 59 3600 ∧ admissibleSquares p=true := by
  obtain ⟨e,hu,mem⟩ := exists_mem_ordinaryCensus_of_cutoff 59 3600 (by norm_num) sd base unit (by simpa using cut)
  exact ⟨e,hu,mem,category_admissibleSquares sd e hu noninv⟩

/-- Every self-dual rank-four category with no nonunit invertibles enters
the pivotal search, including its codegree tests, without any numerical
hypothesis on the category. -/
theorem pivotal_census_entry_of_bound (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4)
    (cut : fusionGlobalFPDim (C := C) ℂ < 3600)
    (noninv : ∀ i : SimpleClass C, i≠fusionUnitClass ℂ → ¬IsTensorInvertible i.rep) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0=fusionUnitClass ℂ ∧
      let P := Parameters.read (ordinaryTensor e)
      P.b ∈ entryDomain 59 ∧ P ∈ pivotalSlice 59 3600 P.b ∧
      ordinaryCodegreeSieve (coefficients P.casimir)=true := by
  obtain ⟨base,unit,_⟩ := category_number_duality ℂ rank
  obtain ⟨e,hu,member,squares⟩ := pivotal_census_entry sd noninv base unit
    cut
  exact ⟨e,hu,((mem_ordinaryCensus ..).mp member).1.2.1,
    pivotalSlice_complete member squares,category_ordinaryCodegreeSieve sd e hu⟩

/-- Rank-four sphericality gives the bound for the pivotal census. -/
theorem pivotal_census_entry_of_rank (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4)
    (noninv : ∀ i : SimpleClass C, i≠fusionUnitClass ℂ → ¬IsTensorInvertible i.rep) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0=fusionUnitClass ℂ ∧
      let P := Parameters.read (ordinaryTensor e)
      P.b ∈ entryDomain 59 ∧ P ∈ pivotalSlice 59 3600 P.b ∧
      ordinaryCodegreeSieve (coefficients P.casimir)=true := by
  obtain ⟨p,hs⟩ := spherical_of_rank_four rank
  exact pivotal_census_entry_of_bound sd rank (selfDual_globalFPDim_lt_3600 sd rank p hs) noninv

end Papers.Rank4

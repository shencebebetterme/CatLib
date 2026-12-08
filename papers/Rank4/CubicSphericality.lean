module

public import CatLib.TensorCategory.Basic

public import papers.Rank4.BoundedSphericality
public import CatLib.Classification.RankFour.CubicCutoff

/-! # Sphericality in the cubic dimension-field branch -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open scoped IntermediateField

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every rank-four complex fusion category whose global Frobenius–Perron
dimension generates a cubic field admits a spherical structure. -/
theorem spherical_of_cubic (rank : Fintype.card (SimpleClass C)=4)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) :
    AdmitsSphericalStructure C := by
  classical
  by_cases sd : SelfDualSimples C
  · by_contra ns
    obtain ⟨e,hu,_⟩ := category_number_duality ℂ rank
    exact ns (spherical_of_globalFPDim_lt_1000 rank (cubic_dimension_cutoff sd e hu ns degree))
  · exact spherical_of_not_selfDualSimples rank sd

end Papers.Rank4

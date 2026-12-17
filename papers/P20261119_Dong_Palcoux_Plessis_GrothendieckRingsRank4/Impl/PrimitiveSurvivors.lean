/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.RTwoObstruction
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PrimitiveModels
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmeticResult
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ThirdMomentResult

/-! # Categorical exclusions and recognition in the primitive rank-four census -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

/-- Every categorifiable member of the primitive candidate lists occurs in
Table 1. The first quadratic row requires the sharp eighteen-root obstruction. -/
theorem classification_of_primitive_candidate {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical)
    (mem : Parameters.read (ordinaryTensor e) ∈
      primitiveModels ++ quadraticFamilyRows ++ sphericalArithmeticRows ++ localInductionRows) :
    ∃! m : Model, m.Represents C := by
  have spherical := not_mem_sphericalArithmeticRows sd e hu p hs
  have third := excluded_by_third_moment sd e hu p hs
  have family : quadraticFamilyRows=(⟨1,1,2,2,2,2,2,2,3,3⟩ : Parameters)::quadraticFamilyRows.tail := rfl
  have two := RTwo.read_ne sd e hu p hs
  simp only [List.mem_append] at third mem
  apply represents_of_primitiveModels sd e hu
  have noQuad : Parameters.read (ordinaryTensor e) ∉ quadraticFamilyRows := by
    rw [family,List.mem_cons]
    exact fun h => h.elim two (fun q => third (Or.inr q))
  tauto

end Papers.Rank4

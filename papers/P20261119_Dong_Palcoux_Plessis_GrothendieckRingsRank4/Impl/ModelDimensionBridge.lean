/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.ModelDimension
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.ModelDimensionFactors

@[expose] public section
namespace Papers.Rank4.ModelDimension
open CatLib CatLib.RankFour CategoryTheory Polynomial
export CatLib.RankFour.ModelDimension (model_charpoly complementMax_lt)

/-- The factorization and its strict separation apply to the actual
category associated to a based row, for every choice of double-dual isomorphisms. -/
theorem represented_dimension_data {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (_rank : Fintype.card (SimpleClass C)=4)
    (m : Model) (rep : m.Represents C) (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    let E := categoricalDimOfIso ℂ s
    let D := fusionGlobalFPDim (C:=C) ℂ
    aeval E (polynomial m)=0 ∧ aeval (D:ℂ) (polynomial m)=0 ∧
      (complementMax m:ℝ)<D ∧ IsIntegral ℤ (E/(D:ℂ)) := by
  exact CatLib.RankFour.ModelDimension.represented_dimension_data m rep p hs s

end Papers.Rank4.ModelDimension

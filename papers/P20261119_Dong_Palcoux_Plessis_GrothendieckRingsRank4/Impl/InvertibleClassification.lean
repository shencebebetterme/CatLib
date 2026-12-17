/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.FixedInvolutionCensus
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Sphericality
public import CatLib.Classification.RankFour.FreeInvolutionClassification

/-! # Table 1 for self-dual rings containing a nonunit invertible -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Put a chosen nonunit invertible in position one. Its action on the last
two simple classes either exchanges them or fixes both. The corresponding
classification in each case gives the unique representing row of Table 1. -/
theorem classification_of_spherical_selfDual_invertible (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (g : SimpleClass C)
    (spherical : AdmitsSphericalStructure C)
    (nonunit : g≠fusionUnitClass ℂ) (inv : IsTensorInvertible g.rep) :
    ∃! m : Model,m.Represents C := by
  classical
  obtain ⟨f,u,_⟩ := category_number_duality ℂ rank
  let j := f.symm g
  have gj : f j=g := f.apply_symm_apply g
  have jn : j≠0 := fun h => nonunit (gj.symm.trans ((congrArg f h).trans u))
  let e := (Equiv.swap (1:Fin 4) j).trans f
  have hu : e 0=fusionUnitClass ℂ := by simpa [e,Equiv.swap_apply_def,Ne.symm jn] using u
  have ge : e 1=g := by simpa [e] using gj
  have dual (i) : fusionDualClass ℂ (e i)=e i := by
    let := simple_rightDual ℂ (e i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e i)))).symm
  have laws : (categoryTable ℂ e).Laws 0 id := by
    simpa [←hu,dual,Function.id_def] using categoryTable_laws ℂ e
  have row := invertibleLabel_of_tensorInvertible e laws 1 (by simpa only [ge] using inv)
  obtain ⟨p,hs⟩ := spherical
  rcases selfDual_invertible_forms _ laws row with ⟨a,b,ht⟩|⟨a,b,c,d,ht,_⟩
  · obtain ⟨m,hm⟩ := FreeInvolution.classification sd e hu p hs ht
    exact Model.unique_of_represents e hm
  · exact Model.unique_of_represents e (fixed_involution_listed sd e hu p hs ht)

/-- The self-dual invertible branch using unconditional rank-four sphericality. -/
theorem classification_of_selfDual_invertible (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C)=4) (g : SimpleClass C)
    (nonunit : g≠fusionUnitClass ℂ) (inv : IsTensorInvertible g.rep) :
    ∃! m : Model,m.Represents C :=
  classification_of_spherical_selfDual_invertible sd rank g (spherical_of_rank_four rank) nonunit inv

end Papers.Rank4


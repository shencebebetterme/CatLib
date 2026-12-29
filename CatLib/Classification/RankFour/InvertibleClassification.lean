/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedInvolutionClassification
public import CatLib.Classification.RankFour.FreeInvolutionClassification

/-! # Table 1 for self-dual rings containing a nonunit invertible

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §6 (v2).
-/

@[expose] public section
namespace CatLib.RankFour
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
  have laws := Census.laws_of_selfDual sd e hu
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
  classification_of_spherical_selfDual_invertible sd rank g (spherical_of_rank_four (by rwa [Nat.card_eq_fintype_card])) nonunit inv

end CatLib.RankFour

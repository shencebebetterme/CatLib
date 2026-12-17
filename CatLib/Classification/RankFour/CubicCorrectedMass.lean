/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:10:37 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicCorrectedAverage
public import CatLib.Classification.RankFour.CubicSmallCodegree

/-! # Total mass of the corrected cubic measure -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The zeroth normalized induction trace is the dimension of the object
being induced. -/
theorem normalizedInductionTrace_zero [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (h : p.IsSpherical) (i : SimpleClass C) :
    RankThree.normalizedInductionTrace p h 0 i=pivotalDimension ℂ p i.rep := by
  let r := ribbonCenterOfSpherical ℂ p h
  let I := (inductionAdjunction (C:=C) ℂ).1
  have hd (j : SimpleClass C) : pivotalDimension ℂ p (j.repᘁ:C)=pivotalDimension ℂ p j.rep :=
    congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (h j.rep).symm
  rw [RankThree.normalizedInductionTrace,RankThree.inductionTwistTrace]
  simp only [Nat.mul_zero,pow_zero,End.one_asHom]
  change ribbonTrace ℂ r (I.obj i.rep) (𝟙 _)/_= _
  rw [centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)]
  apply (div_eq_iff (sphericalGlobalDimension_ne_zero p h)).mpr
  change pivotalDimension ℂ p (inductionEnd i.rep)=_
  unfold inductionEnd
  rw [pivotalDimension_biproduct,Finset.mul_sum]
  simp_rw [pivotalDimension_tensor,hd]
  exact Finset.sum_congr rfl fun j _ => by ring

variable (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- The zeroth corrected moment is one. The contribution of the rational
character vanishes by its orthogonality to the signed dimension. -/
theorem cubic_corrected_mass {P : Parameters} (F : Parameters.CubicFrame P (fun i => positiveLiftDimension sd (e i))) :
    ∑ B : SimpleClass (Center (Cover sd)),cubicCorrectedWeight sd e F B=1 := by
  let d (i : Fin 4) := positiveLiftDimension sd (e i)
  let H := ∑ i,d i^2
  have ne : H≠0 := by
    have z := F.nz ((0:Fin 3).succ)
    change F.τ 0 H≠0 at z
    exact fun e => z (by rw [e,map_zero])
  have diff (i) : cubicIndicatorDifference sd e 0 i=2*d i := by
    rw [cubicIndicatorDifference,normalizedInductionTrace_zero,normalizedInductionTrace_zero,
      dimension_signed_simple,dimension_signed_simple]
    simp [d,two_mul]
  have eq := cubic_weighted_indicator sd e F.correctedRow 0
  simp only [pow_zero,mul_one,diff] at eq
  unfold cubicCorrectedWeight
  rw [eq]
  let g := ∑ i,(F.r i:ℂ)^2
  change (∑ i,((d i/H+(F.r i:ℂ)/(3*g))/2)*(2*d i))=1
  have term (i : Fin 4) : ((d i/H+(F.r i:ℂ)/(3*g))/2)*(2*d i)=
      d i^2/H+((F.r i:ℂ)*d i)/(3*g) := by ring
  simp only [term,Finset.sum_add_distrib,←Finset.sum_div]
  rw [show (∑ i,(F.r i:ℂ)*d i)=0 from F.rational_orthogonal,zero_div,add_zero]
  exact div_self ne

end CatLib.RankFour

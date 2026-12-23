/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:01:51 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidingEquiv
public import CatLib.FusionCategory.Center.DominantCentralizer
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Dimension.Dominant
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer

/-! # Dominance of two centralizing restrictions detects a braiding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts FusionCategory.center
  BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    (E : ClosedSimpleClasses k (Center C))

omit [Fintype (SimpleClass C)] in
theorem dominant_bound (h : IsDominant (E.property.ι ⋙ Center.forget C)) :
    fusionGlobalFPDim (C:=C) k ≤ E.fpDim := by
  let := E.fusionCategory
  exact globalFPDim_le_of_dominant k _ h

omit [Fintype (SimpleClass C)] in
theorem centralizer_product :
    E.fpDim * E.centralizer.fpDim = fusionGlobalFPDim (C:=C) k ^ 2 := by
  rw [ClosedSimpleClasses.fpDim_mul_centralizer_of_ambient_nondegenerate _
    (isMugerNondegenerate_center k),globalFPDim_center k]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem fullOn_of_dominant_centralizer
    (h : IsDominant (E.centralizer.property.ι ⋙ Center.forget C)) :
    FullOn E.property := by
  apply fullOn_of_dominant_family (k:=k) _ _ _ h
  intro X Y x y
  rw [ClosedSimpleClasses.centralizer,centralizerClasses_property] at y
  exact (y X x).symm

theorem section_of_dominant_pair
    (a : IsDominant (E.property.ι ⋙ Center.forget C))
    (b : IsDominant (E.centralizer.property.ι ⋙ Center.forget C)) :
    IsBraidingSection E.property := by
  apply braidingSection k E ((transversal_iff_fullOn k E.isTensor).mpr
    (fullOn_of_dominant_centralizer E b))
  have pos : 0 < fusionGlobalFPDim (C:=C) k := lt_of_lt_of_le zero_lt_one
    (one_le_fusionGlobalFPDim k C)
  have l := dominant_bound E a
  have r := dominant_bound E.centralizer b
  exact le_antisymm (le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left r (pos.le.trans l)).trans
      (by rw [centralizer_product,sq])) pos) l

end CatLib.FusionCenter

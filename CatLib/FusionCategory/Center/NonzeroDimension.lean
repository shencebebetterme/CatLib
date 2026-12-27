/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:08:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.Modular.SplitCriterion
public import CatLib.FusionCategory.Center.PivotalFirstIndicator
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.Modular.NondegenerateSMatrix
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.Modular.IntegerGaussSumOver
import CatLib.TensorCategory.Center.FusionPivotal.Properties
import CatLib.TensorCategory.GlobalDimSpherical.Properties
import CatLib.TensorCategory.Pivotal.SphericalTrace

/-! # Müger's quantum double theorem in arbitrary characteristic

A nonzero intrinsic dimension gives semisimplicity of the center and,
by the square formula, of its center. The pivot on the center gives the canonical
ribbon directly, so its two Gauss sums use the same twist.
The first inverse twist moment also computes the negative sum independently.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (p : PivotalStructure C) (hs : p.IsSpherical)
  (nz : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0)

include hs in
/-- The canonical twist is modular and has both Gauss sums equal to the
global dimension (R505 and R562). No enumeration of simples is required. -/
theorem centerBraidingTwist_modular_gaussSums (h : TensorCategory.globalDim k C ≠ 0) :
    let θ := (centerBraidingTwist p).θ
    TensorCategory.IsModular k θ ∧
      TensorCategory.gaussSum k θ 1 = TensorCategory.globalDim k C ∧
      TensorCategory.gaussSum k θ (-1) = TensorCategory.globalDim k C := by
  let := p
  have : TraceSpherical C := ⟨p.isTraceSpherical_of_isSpherical k hs⟩
  let := AdmitsFusion.ofExisting k C
  rw [TensorCategory.globalDim_eq_categoryDim] at h ⊢
  exact ⟨TensorCategory.Center.isModular_pivotalTwist k inferInstance h,
    TensorCategory.Center.gaussSum_pivotalTwist_one k inferInstance h,
    TensorCategory.Center.gaussSum_pivotalTwist_neg_one k inferInstance h⟩

section
variable [IsFusionCategory k (Center C)]

include nz in
/-- The center of the center is semisimple by the same dimension criterion. -/
theorem centerCenter_fusion_of_ne_zero : IsFusionCategory k (Center (Center C)) := by
  let := FusionCategory.ofExisting k (Center C)
  apply fusionCategory_center_of_intrinsicDim_ne_zero k (Center C)
  rw [FusionCategory.intrinsicDim_center_of_isFusion, FusionCategory.intrinsicDim_eq k C
    (fun i => p.iso.app i.rep)]
  exact pow_ne_zero _ nz

include nz in
theorem sphericalCenterRibbon_modular (h : p.IsSpherical) :
    (sphericalCenterRibbon k p h).IsModular k := by
  let := FusionCategory.ofExisting k (Center C)
  let := BraidedFusionCategory.ofExisting k (Center C)
  rw [← FusionCategory.intrinsicDim_eq k C (fun i => p.iso.app i.rep)] at nz
  exact (centerBraidingTwist_modular_gaussSums k p h nz).1

local instance centerFusionForSums : FusionCategory k (Center C) := FusionCategory.ofExisting k _

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass C)] in
/-- The global dimension read from the canonical center ribbon. -/
theorem sphericalCenterRibbon_dimension :
    ∑ i : SimpleClass (Center C), ribbonSimpleDimensionOver k (sphericalCenterRibbon k p hs) i ^ 2 =
      (categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)) ^ 2 := by
  let := BraidedFusionCategory.ofExisting k (Center C)
  rw [← RibbonStructure.intrinsicDim_eq_sum, FusionCategory.intrinsicDim_center_of_isFusion,
    FusionCategory.intrinsicDim_eq k C (fun i => p.iso.app i.rep)]

/-- The first inverse twist moment computes the negative Gauss sum directly,
without embedding the field into the complex numbers. -/
theorem sphericalCenterRibbon_negative :
    negativeGaussSum k (sphericalCenterRibbon k p hs) =
      categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) := by
  rw [← pivotal_center_negativeGaussSum k p .left .left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver,
    centerDimension_eq_pivotalDimension_over k p _ (centerBraidingTwist_induced p),pow_two,mul_comm]
  rfl

omit [Fintype (SimpleClass C)] in
/-- Both signs in R562, expressed intrinsically and independently of any
enumeration of the original category. -/
theorem sphericalCenterRibbon_gaussSums_intrinsic (h : TensorCategory.globalDim k C ≠ 0) :
    let r := sphericalCenterRibbon k p hs
    positiveGaussSum k r = TensorCategory.globalDim k C ∧
      negativeGaussSum k r = TensorCategory.globalDim k C := by
  let := BraidedFusionCategory.ofExisting k (Center C)
  have s := (centerBraidingTwist_modular_gaussSums k p hs h).2
  exact ⟨(gaussSum_eq_positive k _).symm.trans s.1,
    (gaussSum_eq_negative k _).symm.trans s.2⟩

include nz in
omit [Fintype (SimpleClass C)] in
/-- Both Gauss sums of the spherical center over any algebraically closed
field in which the global dimension is nonzero. -/
theorem sphericalCenterRibbon_gaussSums :
    let r := sphericalCenterRibbon k p hs
    let d := categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
    positiveGaussSum k r = d ∧ negativeGaussSum k r = d := by
  rw [← FusionCategory.intrinsicDim_eq k C (fun i => p.iso.app i.rep)] at nz ⊢
  exact sphericalCenterRibbon_gaussSums_intrinsic k p hs nz

end

/-- The modular structure of Müger 1.2. Semisimplicity of the center follows
from nonvanishing of the given spherical dimension. -/
@[instance_reducible] def modularCenterOfNonzero
    (h : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0) :
    ModularFusionCategory k (Center C) := by
  let := fusion_of_dimension_ne_zero k _ h
  let := FusionCategory.ofExisting k (Center C)
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := PremodularCategory.ofRibbon k (sphericalCenterRibbon k p hs)
  exact ModularFusionCategory.ofModular k (sphericalCenterRibbon_modular k p h hs)

include nz in
/-- Müger 1.2, all three numerical identities for the constructed modular
center. Both finite indexing types are obtained from the category structures. -/
theorem quantumDouble :
    letI := modularCenterOfNonzero k p hs nz
    letI := SimpleClass.fintype k (Center C)
    let r := RibbonCategory.ribbon (C := Center C)
    let d := categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
    (∑ i : SimpleClass (Center C), ribbonSimpleDimensionOver k r i ^ 2) = d ^ 2 ∧
      positiveGaussSum k r = d ∧ negativeGaussSum k r = d := by
  let := fusion_of_dimension_ne_zero k _ nz
  let := FusionCategory.ofExisting k (Center C)
  let := SimpleClass.fintype k (Center C)
  exact ⟨sphericalCenterRibbon_dimension k p hs, sphericalCenterRibbon_gaussSums k p hs nz⟩

end CatLib.FusionCenter

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:08:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Center.PivotalFirstIndicator
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.Modular.NondegenerateSMatrix
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.TensorCategory.Ribbon.Spherical

/-! # Müger's quantum double theorem in arbitrary characteristic

A nonzero intrinsic dimension gives semisimplicity of the center and,
by the square formula, of its center. The modular Gauss sum product and
the first inverse twist moment determine both signs over the ground field.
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

/-- The intrinsic dimension of a spherical category is the sum of squared
pivotal dimensions, with no restriction on characteristic. -/
theorem spherical_dimension_sum [Fintype (SimpleClass C)] (h : p.IsSpherical) :
    categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) =
      ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
  rw [categoricalDimOfIso_eq_pivotal_sum k p]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (h i.rep).symm
  rw [eq, pow_two]

section
variable [IsFusionCategory k (Center C)]

/-- The induced ribbon whenever the center is fusion. -/
def sphericalCenterRibbon (h : p.IsSpherical) : RibbonStructure (Center C) where
  toBraidingTwist := centerBraidingTwist p
  ribbon := (ribbonOfSphericalPivot k (centerPivotal p) (centerPivotal_spherical h)).ribbon

include nz in
/-- The center of the center is semisimple by the same dimension criterion. -/
theorem centerCenter_fusion_of_ne_zero : IsFusionCategory k (Center (Center C)) := by
  let := FusionCategory.ofExisting k (Center C)
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k (Center C)
  apply fusion_of_dimension_ne_zero k (fun i => (centerPivotal p).iso.app i.rep)
  rw [pivotal_center_dimension_square k p (fun i => p.iso.app i.rep)]
  exact pow_ne_zero _ nz

include nz in
theorem sphericalCenterRibbon_modular (h : p.IsSpherical) :
    (sphericalCenterRibbon k p h).IsModular k := by
  let := FusionCategory.ofExisting k (Center C)
  let := BraidedFusionCategory.ofExisting k (Center C)
  let := centerCenter_fusion_of_ne_zero k p nz
  exact (sphericalCenterRibbon k p h).isModular_of_centerFusion k
    (isMugerNondegenerate_center_of_fusion k)

local instance centerFusionForSums : FusionCategory k (Center C) := FusionCategory.ofExisting k _

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]

/-- The global dimension read from the canonical center ribbon. -/
theorem sphericalCenterRibbon_dimension :
    ∑ i : SimpleClass (Center C), ribbonSimpleDimensionOver k (sphericalCenterRibbon k p hs) i ^ 2 =
      (categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)) ^ 2 := by
  rw [spherical_dimension_sum k p hs]
  simp_rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  exact center_ribbon_globalDimension_square_over k p _ (centerBraidingTwist_induced p)
    fun i => congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm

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

include nz in
/-- Both Gauss sums of the spherical center over any algebraically closed
field in which the global dimension is nonzero. -/
theorem sphericalCenterRibbon_gaussSums :
    let r := sphericalCenterRibbon k p hs
    let d := categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
    positiveGaussSum k r = d ∧ negativeGaussSum k r = d := by
  let := FusionCategory.ofExisting k (Center C)
  have neg := sphericalCenterRibbon_negative k p hs
  refine ⟨mul_right_cancel₀ nz ?_,neg⟩
  have prod := positive_mul_negativeGaussSum k _ (sphericalCenterRibbon_modular k p nz hs)
  rw [neg,sphericalCenterRibbon_dimension k p hs,pow_two] at prod
  exact prod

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
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k (Center C)
  exact ⟨sphericalCenterRibbon_dimension k p hs, sphericalCenterRibbon_gaussSums k p hs nz⟩

end CatLib.FusionCenter

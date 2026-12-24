/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:49:57 +08:00
-/
module

public import CatLib.Modular.DNumber
public import CatLib.Modular.RibbonDivisibility

/-! # The d-number property in a spherical center

The spherical global dimension normalizes the modular datum of the center.
Its simple dimensions are those of the underlying objects in the base.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C) (hs : p.IsSpherical)

section Modular
variable [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular k)
include hm

/-- A square root of the global dimension of a modular category is a d-number. -/
theorem modular_normalization_isDNumber {δ : k}
    (hδ : δ ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2) : IsDNumberIn δ := by
  apply (modularDatumOfRibbon k r hm).normalization_isDNumber
  change δ ^ 2 = ∑ i, r.sMatrix k (fusionUnitClass k) i ^ 2
  simpa only [sMatrix_vacuum_over] using hδ

/-- The ribbon dimension of a simple in a modular category is a d-number. -/
theorem modular_simple_dimension_isDNumber (i : SimpleClass C) :
    IsDNumberIn (ribbonSimpleDimensionOver k r i) := by
  rw [← sMatrix_vacuum_over]
  exact (modularDatumOfRibbon k r hm).dimension_isDNumber i

end Modular
include hs

/-- The global dimension of a spherical fusion category is a d-number. -/
theorem spherical_dimension_isDNumber [Fintype (SimpleClass C)] :
    IsDNumberIn (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) := by
  let := FusionCategory.center k C
  let := SimpleClass.fintype k (Center C)
  let r := ribbonCenterOfSpherical k p hs
  apply modular_normalization_isDNumber k r (centerRibbon_isModular_over k p hs)
  simpa only [ribbonTrace_id_eq_ribbonSimpleDimensionOver] using
    (sphericalCenter_dimension_square k p hs).symm

/-- The dimension of the underlying object of a central simple generates
a Galois-stable ideal of algebraic integers. -/
theorem central_simple_dimension_isDNumber (Z : Center C) [Simple Z] :
    IsDNumberIn (pivotalDimension k p Z.1) := by
  let := FusionCategory.center k C
  let := SimpleClass.fintype k (Center C)
  let r := ribbonCenterOfSpherical k p hs
  have h := modular_simple_dimension_isDNumber k r (centerRibbon_isModular_over k p hs)
    (SimpleClass.of Z)
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver k r,
    centerDimension_eq_pivotalDimension_over k p r (centerBraidingTwist_induced p)] at h
  let e := (Center.forget C).mapIso (SimpleClass.repOfIso Z)
  have eq : pivotalDimension k p (SimpleClass.of Z).rep.1 = pivotalDimension k p Z.1 :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (pivotalDimension_iso p e)
  rwa [eq] at h

/-- Braiding supplies the half-braiding of a simple object. Degeneracy
of the braiding is allowed. -/
theorem braided_spherical_dimension_isDNumber [BraidedCategory C] (X : C) [Simple X] :
    IsDNumberIn (pivotalDimension k p X) := by
  let A := (Center.ofBraided C).obj X
  let : Simple ((Center.forget C).obj A) := inferInstanceAs (Simple X)
  let : Simple A := (Center.forget C).simple_of_simple_obj A
  exact central_simple_dimension_isDNumber k p hs A

end CatLib.FusionCenter

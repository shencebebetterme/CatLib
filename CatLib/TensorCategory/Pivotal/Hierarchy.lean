/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:22:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SphericalTrace
public import CatLib.TensorCategory.Basic

/-! # Pivotal and spherical categories

A pivotal category carries right duals and a monoidal identification with
the double dual. A spherical category additionally identifies the two
traces of each endomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

/-- A rigid monoidal category equipped with its chosen pivotal structure. -/
class PivotalCategory (C : Type*) [Category* C] where
  /-- The tensor product on which the pivot is defined. -/
  [monoidal : MonoidalCategory C]
  /-- The chosen duals used to form the double dual. -/
  [rigid : RigidCategory C]
  /-- The monoidal identification of each object with its double dual. -/
  pivotal : PivotalStructure C

attribute [instance_reducible] PivotalCategory.monoidal PivotalCategory.rigid
attribute [instance 100] PivotalCategory.monoidal PivotalCategory.rigid

/-- A pivotal category in which the left and right traces agree on every endomorphism. -/
class SphericalCategory (C : Type*) [Category* C] extends PivotalCategory C where
  /-- The two ways to close a strand give the same endomorphism of the unit. -/
  traceSpherical : pivotal.IsTraceSpherical

/-- The common trace associated to the chosen spherical structure. -/
abbrev SphericalCategory.trace {C : Type*} [Category* C] [SphericalCategory C]
    {X : C} (f : X ⟶ X) := (PivotalCategory.pivotal (C := C)).leftTrace f

/-- Taking right duals preserves the spherical dimension. -/
theorem SphericalCategory.dim_dual (C : Type*) [Category* C] [SphericalCategory C] (X : C) :
    (PivotalCategory.pivotal (C := C)).dim X = (PivotalCategory.pivotal (C := C)).dim (Xᘁ : C) :=
  (SphericalCategory.traceSpherical (C := C)).isSpherical X

/-- A fusion category with a pivot on its given right duals. -/
@[class] structure PivotalFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends PivotalCategory C, FusionCategory k C

set_option synthInstance.checkSynthOrder false in
instance PivotalFusionCategory.instPivotalCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PivotalFusionCategory k field C cat] : @PivotalCategory C cat := s.toPivotalCategory

instance PivotalFusionCategory.instFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PivotalFusionCategory k field C cat] :
    @FusionCategory k field C cat := s.toFusionCategory

/-- A pivotal fusion category with spherical traces for the very same pivot. -/
@[class] structure SphericalFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends SphericalCategory C, PivotalFusionCategory k C

set_option synthInstance.checkSynthOrder false in
instance SphericalFusionCategory.instSphericalCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @SphericalFusionCategory k field C cat] : @SphericalCategory C cat := s.toSphericalCategory

instance SphericalFusionCategory.instPivotalFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @SphericalFusionCategory k field C cat] :
    @PivotalFusionCategory k field C cat := s.toPivotalFusionCategory

section
attribute [local instance 200] MultitensorCategory.monoidal MultitensorCategory.rigid

/-- Equip a fusion category with an explicit pivot on its existing right duals. -/
abbrev PivotalFusionCategory.ofPivotal (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C) : PivotalFusionCategory k C where
  toFusionCategory := inferInstance
  pivotal := p

/-- Choose a pivot whose two categorical traces agree over the given field. -/
abbrev SphericalFusionCategory.ofTraceSpherical (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C) (h : p.IsTraceSpherical) : SphericalFusionCategory k C where
  toPivotalFusionCategory := PivotalFusionCategory.ofPivotal k p
  traceSpherical := h

/-- In a split fusion category the dimensions of dual objects detect sphericality. -/
abbrev SphericalFusionCategory.ofSplit (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C)
    (split : ∀ (V : C) [Simple V] (f : V ⟶ V), ∃ s : k, s • 𝟙 V = f)
    (h : p.IsSpherical) : SphericalFusionCategory k C :=
  ofTraceSpherical k p (p.isTraceSpherical_of_split k split h)

/-- Package the dimension criterion of EGNO as a spherical fusion category. -/
abbrev SphericalFusionCategory.ofSpherical (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) (h : p.IsSpherical) : SphericalFusionCategory k C :=
  ofTraceSpherical k p (p.isTraceSpherical_of_isSpherical k h)

end

end CatLib

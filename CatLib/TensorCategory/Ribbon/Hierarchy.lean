/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:22:57 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.Pivotal.Hierarchy
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-! # Balanced, ribbon and modular categories

A ribbon category has the pivotal structure obtained by composing its twist
with the Drinfeld isomorphism. Its two pivotal closures compute the ribbon
trace. Modularity is the nonsingularity of the resulting unnormalized S-matrix.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace CatLib

variable {C : Type*} [Category* C]

/-- A braided monoidal category with a chosen balancing automorphism of the identity. -/
class BalancedCategory (C : Type*) [Category* C] where
  /-- The tensor product on which the balancing is defined. -/
  [monoidal : MonoidalCategory C]
  /-- The braiding appearing in the balancing law. -/
  [braided : BraidedCategory C]
  /-- The twist of the balanced category. -/
  twist : BraidingTwist C

attribute [instance_reducible] BalancedCategory.monoidal BalancedCategory.braided
attribute [instance 100] BalancedCategory.monoidal BalancedCategory.braided

/-- A rigid braided monoidal category carrying a twist compatible with duality. -/
class RibbonCategory (C : Type*) [Category* C] where
  /-- The tensor product on the category. -/
  [monoidal : MonoidalCategory C]
  /-- The chosen braiding. -/
  [braided : BraidedCategory C]
  /-- The left and right duals for this tensor product. -/
  [rigid : RigidCategory C]
  /-- The balancing and its duality law. -/
  ribbon : RibbonStructure C

attribute [instance_reducible] RibbonCategory.monoidal RibbonCategory.braided RibbonCategory.rigid
attribute [instance 100] RibbonCategory.monoidal RibbonCategory.braided RibbonCategory.rigid

/-- The underlying balancing of a ribbon category. -/
@[instance_reducible] instance (priority := 100) RibbonCategory.toBalancedCategory [RibbonCategory C] : BalancedCategory C where
  twist := (RibbonCategory.ribbon (C := C)).toBraidingTwist

/-- A ribbon category carries the spherical pivot determined by its twist. -/
@[instance_reducible] instance (priority := 100) RibbonCategory.toSphericalCategory [RibbonCategory C] : SphericalCategory C where
  pivotal := (RibbonCategory.ribbon (C := C)).toBraidingTwist.toPivotal
  traceSpherical := (RibbonCategory.ribbon (C := C)).isTraceSpherical

/-- The categorical trace for the induced spherical pivot computes the given ribbon trace. -/
theorem RibbonCategory.trace_eq [RibbonCategory C] {X : C} (f : X ⟶ X) :
    SphericalCategory.trace f = ((RibbonCategory.ribbon (C := C)).trace f).asHom := rfl

/-- A braided fusion category equipped with a twist satisfying the balancing law. -/
@[class] structure BalancedFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends BalancedCategory C, BraidedFusionCategory k C

set_option synthInstance.checkSynthOrder false in
instance BalancedFusionCategory.instBalancedCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @BalancedFusionCategory k field C cat] : @BalancedCategory C cat :=
  s.toBalancedCategory

instance BalancedFusionCategory.instBraidedFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @BalancedFusionCategory k field C cat] :
    @BraidedFusionCategory k field C cat := s.toBraidedFusionCategory

/-- Give a braided fusion category a specified twist. -/
abbrev BalancedFusionCategory.ofTwist (k : Type*) [Field k] {C : Type*} [Category* C]
    [B : BraidedFusionCategory k C] (t : @BraidingTwist C _ B.monoidal B.braided) :
    BalancedFusionCategory k C where
  toBraidedFusionCategory := B
  twist := t

/-- A premodular category over a field is a ribbon fusion category. -/
@[class] structure PremodularCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends RibbonCategory C, BraidedFusionCategory k C

set_option synthInstance.checkSynthOrder false in
instance PremodularCategory.instRibbonCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PremodularCategory k field C cat] : @RibbonCategory C cat := s.toRibbonCategory

instance PremodularCategory.instBraidedFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PremodularCategory k field C cat] :
    @BraidedFusionCategory k field C cat := s.toBraidedFusionCategory

/-- A ribbon fusion category carries the balancing given by its chosen ribbon. -/
instance PremodularCategory.instBalancedFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PremodularCategory k field C cat] :
    @BalancedFusionCategory k field C cat where
  toBraidedFusionCategory := s.toBraidedFusionCategory
  twist := s.ribbon.toBraidingTwist

/-- A ribbon fusion category over a field. -/
abbrev RibbonFusionCategory := PremodularCategory

/-- The spherical fusion structure canonically induced by the ribbon twist. -/
@[instance_reducible] def PremodularCategory.toSphericalFusionCategory
    (k : Type*) [Field k] (C : Type*) [Category* C] [P : PremodularCategory k C] :
    SphericalFusionCategory k C where
  toFusionCategory := inferInstance
  pivotal := P.ribbon.toBraidingTwist.toPivotal
  traceSpherical := P.ribbon.isTraceSpherical

instance PremodularCategory.instSphericalFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PremodularCategory k field C cat] :
    @SphericalFusionCategory k field C cat := @PremodularCategory.toSphericalFusionCategory k field C cat s

/-- A ribbon fusion category whose unnormalized S-matrix is invertible over the base field. -/
@[class] structure ModularFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends PremodularCategory k C where
  /-- Nonsingularity of the matrix of ribbon traces of double braidings. -/
  modular : ribbon.IsModular k

instance ModularFusionCategory.instPremodularCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @ModularFusionCategory k field C cat] :
    @PremodularCategory k field C cat := s.toPremodularCategory

/-- Use an explicit ribbon structure on the tensor product and braiding already chosen. -/
abbrev PremodularCategory.ofRibbon (k : Type*) [Field k] {C : Type*} [Category* C]
    [B : BraidedFusionCategory k C] (r : @RibbonStructure C _ B.monoidal B.braided B.rigid.toRightRigidCategory) :
    PremodularCategory k C where
  toBraidedFusionCategory := inferInstance
  ribbon := r

/-- Promote a premodular category by proving nonsingularity of its unnormalized S-matrix. -/
abbrev ModularFusionCategory.ofModular (k : Type*) [Field k] {C : Type*} [Category* C]
    [P : PremodularCategory k C] (h : P.ribbon.IsModular k) :
    ModularFusionCategory k C where
  toPremodularCategory := inferInstance
  modular := h

/-- The categorical S-matrix is a unit for any enumeration of the simple classes. -/
theorem ModularFusionCategory.isUnit_sMatrix (k : Type*) [Field k] {C : Type*} [Category* C]
    [M : ModularFusionCategory k C] [ft : Fintype (SimpleClass C)] [dec : DecidableEq (SimpleClass C)] :
    IsUnit (M.ribbon.sMatrix k) := by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply isUnit_iff_ne_zero.mpr
  let ft₀ := @Fintype.ofFinite (SimpleClass C) (FiniteAbelianCategory.finite_simples (k := k) (C := C))
  rw [Subsingleton.elim ft ft₀, Subsingleton.elim dec (Classical.decEq (SimpleClass C))]
  exact M.modular

/-- The conventional name for a modular fusion category. -/
abbrev ModularTensorCategory := ModularFusionCategory

end CatLib

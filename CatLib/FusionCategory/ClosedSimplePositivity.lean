/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:10:37 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.Modular.PositiveTwist
public import CatLib.TensorCategory.UnitScalar

/-! # Scalar traces and positivity in fusion subcategories

The inclusion of the supported subcategory preserves the scalar trace of
every ribbon endomorphism. In particular positivity passes to the restricted
ribbon in arbitrary universes. The positivity statement was first proved by
Ce Shen in `CatLib.FusionCategory.Fermionic.LineCentralizer`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem ClosedSimpleClasses.restrictRibbon_scalarTrace {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C) (r : RibbonStructure C) {X : S.Category} (f : X ⟶ X) :
    ribbonTrace k (S.restrictRibbon r) X f = ribbonTrace k r X.obj f.hom := by
  change (TensorCategory.unitEndEquiv S.Category k).symm ((S.restrictRibbon r).trace f) =
    (TensorCategory.unitEndEquiv C k).symm (r.trace f.hom)
  rw [← TensorCategory.endScalar_eq_unitEndEquiv, ← TensorCategory.endScalar_eq_unitEndEquiv,
    TensorCategory.endScalar_fullSubcategory, S.restrictRibbon_trace]

/-- The same object has the same dimension, for both dimension functions. -/
theorem Fermionic.restricted_positive {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {r : RibbonStructure C} (A : ClosedSimpleClasses ℂ C)
    (hr : PositiveRibbon r) :
    letI := BraidedFusionCategory.ofExisting ℂ A.Category
    PositiveRibbon (A.restrictRibbon r) := by
  let := BraidedFusionCategory.ofExisting ℂ A.Category
  intro i
  let := A.simple_underlying i.rep
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension, A.restrictRibbon_scalarTrace, A.fpDim_obj]
  exact hr.dimension i.rep.obj

end CatLib

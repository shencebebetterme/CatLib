/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:38:54 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Ribbon.MonodromyTrace
public import CatLib.TensorCategory.SubcategoryModular.Properties
public import CatLib.TensorCategory.ModularSubcategory

/-! # Restriction of a ribbon to a fusion subcategory

A dual- and fusion-closed set of simples inherits the ambient twist and ribbon trace.
The inclusion uses the inherited right dual, so cups, caps and mates can be compared
as morphisms in the original category.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
namespace CatLib.ClosedSimpleClasses

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [F : FusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

@[simp] theorem rightDual_obj (X : S.Category) : (Xᘁ : S.Category).obj = X.objᘁ := rfl

@[simp] theorem coevaluation_hom (X : S.Category) :
    (η_ X (Xᘁ)).hom = η_ X.obj X.objᘁ := rfl

@[simp] theorem evaluation_hom (X : S.Category) :
    (ε_ X (Xᘁ)).hom = ε_ X.obj X.objᘁ := rfl

/-- Forming the dual morphism commutes with the inclusion. -/
@[simp] theorem rightAdjointMate_hom {X Y : S.Category} (f : X ⟶ Y) :
    (fᘁ).hom = (f.hom)ᘁ := rfl

variable [BraidedCategory C]

/-- Restrict a chosen ambient ribbon to the full subcategory on the supported objects. -/
def restrictRibbon (r : RibbonStructure C) : RibbonStructure S.Category :=
  RibbonStructure.ofTwist (TensorCategory.restrictTwist S.property r.θ)
    (TensorCategory.isRibbon_restrictTwist S.property r.θ (fun _ => S.rightDual_mem) r.isRibbonTwist)

/-- The supported subcategory is modular exactly when its inherited ribbon is. -/
theorem isModularSubcategory_iff (r : RibbonStructure C) :
    TensorCategory.IsModularSubcategory k r.θ S.property ↔ (S.restrictRibbon r).IsModular k :=
  TensorCategory.isModularSubcategory_iff_restrictTwist k r.θ S.property (fun _ => S.rightDual_mem)

/-- Under the inclusion, the trace on every endomorphism is the given ambient ribbon trace. -/
theorem restrictRibbon_trace (r : RibbonStructure C) {X : S.Category} (f : X ⟶ X) :
    ((S.restrictRibbon r).trace f).asHom.hom = (r.trace f.hom).asHom := rfl

/-- In the inherited labeling, the S-matrix is the principal submatrix on supported simples. -/
theorem restrictRibbon_sMatrix (r : RibbonStructure C) (i j : SimpleClass S.Category) :
    (S.restrictRibbon r).sMatrix k i j = r.sMatrix k (S.simpleEquiv i).1 (S.simpleEquiv j).1 :=
  TensorCategory.sMatrix_restrictTwist k r.θ S.property (fun _ => S.rightDual_mem)
    i j _ _ (S.underlyingRepIso i).symm (S.underlyingRepIso j).symm

/-- On a closed set of labels, modularity is equivalent to nonsingularity of the
corresponding principal block of the ambient S-matrix. -/
theorem restrictRibbon_isModular_iff (r : RibbonStructure C) [DecidableEq (SimpleClass C)] [DecidablePred S.mem] :
    (S.restrictRibbon r).IsModular k ↔
      ((r.sMatrix k).submatrix (Subtype.val (p := S.mem)) Subtype.val).det ≠ 0 := by
  classical
  rw [(S.restrictRibbon r).isModular_iff_det_submatrix_ne_zero k S.simpleEquiv.symm]
  have block : ((S.restrictRibbon r).sMatrix k).submatrix S.simpleEquiv.symm S.simpleEquiv.symm =
      (r.sMatrix k).submatrix (Subtype.val (p := S.mem)) Subtype.val := by
    ext i j
    simp [Matrix.submatrix_apply, restrictRibbon_sMatrix]
  rw [block]

/-- Package the inherited fusion and ribbon structures using the CatLib hierarchy. -/
@[instance_reducible] def premodularCategory (r : RibbonStructure C) :
    PremodularCategory k S.Category := by
  letI := S.fusionCategory
  letI := BraidedFusionCategory.ofExisting k S.Category
  exact PremodularCategory.ofRibbon k (S.restrictRibbon r)

/-- A nonsingular principal block gives a modular fusion category on the supported objects. -/
@[instance_reducible] def modularFusionCategory (r : RibbonStructure C)
    [DecidableEq (SimpleClass C)] [DecidablePred S.mem]
    (h : ((r.sMatrix k).submatrix (Subtype.val (p := S.mem)) Subtype.val).det ≠ 0) :
    ModularFusionCategory k S.Category := by
  letI := S.premodularCategory r
  exact ModularFusionCategory.ofModular k ((S.restrictRibbon_isModular_iff r).2 h)

end CatLib.ClosedSimpleClasses

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:38:54 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Ribbon.MonodromyTrace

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
    (η_ X (Xᘁ)).hom = η_ X.obj X.objᘁ := by
  change S.property.ι.map (S.property.ι.preimage _) = _
  rw [Functor.map_preimage]
  change 𝟙 _ ≫ η_ X.obj X.objᘁ ≫ 𝟙 _ = _
  simp

@[simp] theorem evaluation_hom (X : S.Category) :
    (ε_ X (Xᘁ)).hom = ε_ X.obj X.objᘁ := by
  change S.property.ι.map (S.property.ι.preimage _) = _
  rw [Functor.map_preimage]
  change 𝟙 _ ≫ ε_ X.obj X.objᘁ ≫ 𝟙 _ = _
  simp

/-- Forming the dual morphism commutes with the inclusion. -/
@[simp] theorem rightAdjointMate_hom {X Y : S.Category} (f : X ⟶ Y) :
    (fᘁ).hom = (f.hom)ᘁ := by
  simp [rightAdjointMate]

variable [BraidedCategory C]

/-- Restrict a chosen ambient ribbon to the full subcategory on the supported objects. -/
def restrictRibbon (r : RibbonStructure C) : RibbonStructure S.Category where
  θ := NatIso.ofComponents (fun X => S.property.isoMk (r.θ.app X.obj)) (by
    intro X Y f
    apply S.property.ι.map_injective
    exact r.θ.hom.naturality f.hom)
  tensor X Y := S.property.ι.map_injective (r.tensor X.obj Y.obj)
  ribbon X := by
    apply S.property.ι.map_injective
    change (rightAdjointMate (S.property.homMk (r.θ.hom.app X.obj) : X ⟶ X)).hom = _
    rw [rightAdjointMate_hom]
    exact r.ribbon X.obj

/-- Under the inclusion, the trace on every endomorphism is the given ambient ribbon trace. -/
theorem restrictRibbon_trace (r : RibbonStructure C) {X : S.Category} (f : X ⟶ X) :
    ((S.restrictRibbon r).trace f).asHom.hom = (r.trace f.hom).asHom := by
  rw [RibbonStructure.trace_eq_closure, RibbonStructure.trace_eq_closure]
  change (η_ X (Xᘁ)).hom ≫ (f.hom ≫ r.θ.hom.app X.obj) ▷ X.objᘁ ≫
    (β_ X.obj X.objᘁ).hom ≫ (ε_ X (Xᘁ)).hom = _
  rw [coevaluation_hom, evaluation_hom]

/-- In the inherited labeling, the S-matrix is the principal submatrix on supported simples. -/
theorem restrictRibbon_sMatrix (r : RibbonStructure C) (i j : SimpleClass S.Category) :
    (S.restrictRibbon r).sMatrix k i j = r.sMatrix k (S.simpleEquiv i).1 (S.simpleEquiv j).1 := by
  let z := r.sMatrix k (S.simpleEquiv i).1 (S.simpleEquiv j).1
  apply (TensorCategory.unitEndEquiv (C := S.Category) (k := k)).symm_apply_eq.mpr
  apply End.ext
  apply S.property.ι.map_injective
  change ((S.restrictRibbon r).trace (doubleBraiding i.rep j.rep).hom).asHom.hom = z • 𝟙 _
  rw [restrictRibbon_trace]
  change (r.trace (doubleBraiding i.rep.obj j.rep.obj).hom).asHom = _
  rw [r.trace_doubleBraiding_iso (S.underlyingRepIso i).symm (S.underlyingRepIso j).symm]
  exact congrArg End.asHom ((TensorCategory.unitEndEquiv (C := C) (k := k)).apply_symm_apply _).symm

/-- On a closed set of labels, modularity is equivalent to nonsingularity of the
corresponding principal block of the ambient S-matrix. -/
theorem restrictRibbon_isModular_iff (r : RibbonStructure C) [DecidableEq (SimpleClass C)] [DecidablePred S.mem] :
    (S.restrictRibbon r).IsModular k ↔
      ((r.sMatrix k).submatrix (Subtype.val (p := S.mem)) Subtype.val).det ≠ 0 := by
  classical
  let : Finite (SimpleClass S.Category) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass S.Category)
  change ((S.restrictRibbon r).sMatrix k).det ≠ 0 ↔ _
  rw [← Matrix.det_submatrix_equiv_self S.simpleEquiv.symm]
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

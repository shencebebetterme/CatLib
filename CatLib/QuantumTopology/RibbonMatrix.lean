/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:30:14 +08:00
-/
module

public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.TensorCategory.Ribbon.MonodromyTrace
public import CatLib.TensorCategory.TwistScalar
public import CatLib.TensorCategory.ModularTensorCategory
public import CatLib.TensorCategory.ModularRelations

/-! # Ribbon dimensions and Hopf link matrices under reindexing

Use the equivalence on isomorphism classes. Neither diagonalizing the
fusion rules nor choosing a normalized matrix is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory Limits MonoidalCategory FusionCenter
open scoped Classical

section Ribbon
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

def ribbon (θ : 𝟭 C ≅ 𝟭 C) (h : CatLib.TensorCategory.IsRibbon θ) : RibbonStructure C where
  θ := θ
  tensor X Y := (h.1 X Y).trans (Category.assoc _ _ _).symm
  ribbon := h.2

theorem isRibbon (r : RibbonStructure C) : CatLib.TensorCategory.IsRibbon r.θ :=
  ⟨fun X Y => (r.tensor X Y).trans (Category.assoc _ _ _), r.ribbon⟩

theorem trace (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    CatLib.TensorCategory.ribbonTrace r.θ f = (r.trace f).asHom := by
  rw [RibbonStructure.trace, drinfeldIso_hom]
  rfl
end Ribbon

section Data
variable (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (r : RibbonStructure C)

theorem dimension (i : SimpleClass C) :
    CatLib.TensorCategory.ribbonScalarDim k r.θ i.rep = ribbonSimpleDimensionOver k r i := by
  rw [TensorCategory.ribbonScalarDim, TensorCategory.ribbonDim, trace,
    TensorCategory.endScalar_eq_unitEndEquiv]
  exact ribbonTrace_id_eq_ribbonSimpleDimensionOver k r i

theorem twist [IsAlgClosed k] (i : SimpleClass C) :
    CatLib.TensorCategory.twistScalar k r.θ i.rep = twistScalar k r i := by
  rw [TensorCategory.twistScalar, ← twistScalar_smul_id k r i]
  exact CatLib.endScalar_smul_id k (id_nonzero i.rep) _

theorem entry (i j : SimpleClass C) :
    CatLib.TensorCategory.sMatrix k r.θ i j = r.sMatrix k i j := by
  unfold CatLib.TensorCategory.sMatrix CatLib.TensorCategory.sPairing
  rw [trace, TensorCategory.endScalar_eq_unitEndEquiv]
  rfl

theorem matrixS : TensorCategory.sMatrix k r.θ = r.sMatrix k :=
  Matrix.ext (entry k r)

theorem modular_iff :
    TensorCategory.IsModularTensorCategory k r.θ ↔ r.IsModular k := by
  let := SimpleClass.fintype k C
  constructor
  · rintro ⟨_, ft, h⟩
    obtain rfl : ft = SimpleClass.fintype k C := Subsingleton.elim _ _
    change (r.sMatrix k).det ≠ 0
    rw [← matrixS]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  · intro h
    refine ⟨⟨AdmitsFusion.ofExisting k C, isRibbon r⟩, inferInstance, ?_⟩
    rw [matrixS, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr h

theorem premodular : CatLib.TensorCategory.IsPremodular k r.θ :=
  ⟨AdmitsFusion.ofExisting k C, isRibbon r⟩

theorem premodularDim [Fintype (SimpleClass C)] :
    CatLib.TensorCategory.premodularDim k r.θ = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2 := by
  rw [CatLib.TensorCategory.IsPremodular.premodularDim_eq_sum k (premodular k r)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (dimension k r i)

theorem modularCriterion :
    CatLib.TensorCategory.IsModular k r.θ ↔ r.IsModular k := by
  let := SimpleClass.fintype k C
  rw [← modular_iff]
  constructor
  · intro h
    exact ⟨h.1, inferInstance, (Matrix.isUnit_iff_isUnit_det _).mpr
      (CatLib.TensorCategory.IsModular.isUnit_det_sMatrix k h)⟩
  · rintro ⟨p, _, h⟩
    exact ⟨p, inferInstance, Matrix.nondegenerate_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero⟩

end Data
end CatLib.QuantumTopology

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:30:14 +08:00
-/
module

public import CatLib.QuantumTopology.Fusion
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.TensorCategory.Ribbon.MonodromyTrace
public import Canon.Lemmas.TensorCat.TwistScalar
public import Canon.TensorCat.ModularTensorCategory
public import Canon.Lemmas.TensorCat.ModularRelations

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

def ribbon (θ : 𝟭 C ≅ 𝟭 C) (h : TensorCat.IsRibbon θ) : RibbonStructure C where
  θ := θ
  tensor X Y := (h.1 X Y).trans (Category.assoc _ _ _).symm
  ribbon := h.2

theorem isRibbon (r : RibbonStructure C) : TensorCat.IsRibbon r.θ :=
  ⟨fun X Y => (r.tensor X Y).trans (Category.assoc _ _ _), r.ribbon⟩

theorem trace (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    TensorCat.ribbonTrace r.θ f = (r.trace f).asHom := by
  rw [RibbonStructure.trace, drinfeldIso_hom]
  rfl
end Ribbon

section Data
variable (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (r : RibbonStructure C)

theorem dimension (i : SimpleClass C) :
    TensorCat.ribbonScalarDim k r.θ ((labels C) i).out = ribbonSimpleDimensionOver k r i := by
  rw [TensorCat.ribbonScalarDim, TensorCat.ribbonDim, trace, endScalar,
    ← ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  have h := r.trace_conjugate (labelIso C i) (𝟙 _)
  rw [Category.id_comp, Iso.inv_hom_id] at h
  exact congrArg (TensorCategory.unitEndEquiv C k).symm h.symm

theorem twist [IsAlgClosed k] (i : SimpleClass C) :
    TensorCat.twistScalar k r.θ (labels C i).out = twistScalar k r i := by
  rw [TensorCat.twistScalar_eq_of_iso k r.θ (labelIso C i), TensorCat.twistScalar,
    ← twistScalar_smul_id k r i]
  exact TensorCat.endScalar_smul_id k (id_nonzero i.rep) _

theorem entry (i j : SimpleClass C) :
    TensorCat.sMatrix k r.θ (labels C i) (labels C j) = r.sMatrix k i j := by
  unfold TensorCat.sMatrix TensorCat.sPairing
  rw [trace, endScalar]
  exact congrArg (TensorCategory.unitEndEquiv C k).symm
    (r.trace_doubleBraiding_iso (labelIso C i) (labelIso C j))

theorem modular_iff :
    TensorCat.IsModularTensorCategory k r.θ ↔ r.IsModular k := by
  let := SimpleClass.fintype k C
  have eq : r.sMatrix k = (TensorCat.sMatrix k r.θ).submatrix (labels C) (labels C) :=
    Matrix.ext fun i j => (entry k r i j).symm
  constructor
  · rintro ⟨_, ft, h⟩
    change (r.sMatrix k).det ≠ 0
    rw [eq, Matrix.det_submatrix_equiv_self]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  · intro h
    let := Fintype.ofEquiv _ (labels C)
    refine ⟨⟨isFusion k C, isRibbon r⟩, inferInstance, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
    rw [← Matrix.det_submatrix_equiv_self (labels C), ← eq]
    exact isUnit_iff_ne_zero.mpr h

theorem premodular : TensorCat.IsPremodular k r.θ :=
  ⟨isFusion k C, isRibbon r⟩

theorem premodularDim [Fintype (SimpleClass C)] :
    TensorCat.premodularDim k r.θ = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2 := by
  let := Fintype.ofEquiv _ (labels C)
  rw [TensorCat.IsPremodular.premodularDim_eq_sum k (premodular k r)]
  exact (Equiv.sum_comp (labels C) (fun i => TensorCat.ribbonScalarDim k r.θ i.out ^ 2)).symm.trans
    (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (dimension k r i))

theorem modularCriterion :
    TensorCat.IsModular k r.θ ↔ r.IsModular k := by
  let := SimpleClass.fintype k C
  let := Fintype.ofEquiv _ (labels C)
  rw [← modular_iff]
  constructor
  · intro h
    exact ⟨h.1, inferInstance, (Matrix.isUnit_iff_isUnit_det _).mpr
      (TensorCat.IsModular.isUnit_det_sMatrix k h)⟩
  · rintro ⟨p, _, h⟩
    exact ⟨p, inferInstance, Matrix.nondegenerate_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero⟩

end Data
end CatLib.QuantumTopology

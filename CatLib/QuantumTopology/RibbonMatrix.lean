/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:30:14 +08:00
-/
module
public import CatLib.TensorCategory.Modular

public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.TensorCategory.Ribbon.MonodromyTrace
public import CatLib.TensorCategory.TwistScalar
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
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

theorem trace (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    CatLib.TensorCategory.ribbonTrace r.θ f = (r.trace f).asHom := rfl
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

theorem premodularDim [Fintype (SimpleClass C)] :
    CatLib.TensorCategory.premodularDim k r.θ = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2 := by
  rw [CatLib.TensorCategory.IsPremodular.premodularDim_eq_sum k (r.premodular k)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (dimension k r i)

end Data
end CatLib.QuantumTopology

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:06:31 +08:00
-/
module

public import CatLib.Modular.PositiveTwist
public import CatLib.TensorCategory.Equivalence.Modular
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Transport of simple ribbon data

The equality of twists on all objects of a braided equivalence gives
equality of scalar twists and Hopf-link matrices on simple classes.
This requires neither positivity nor a choice of complex embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEquivalence
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    (E : LinearBraidedEquivalence k C D) {r : RibbonStructure C} {s : RibbonStructure D}
    (h : TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ)
include h

/-- The scalar twist on the corresponding simple representative. -/
theorem twistScalar_map (i : SimpleClass C) :
    twistScalar k s (SimpleClass.mapEquivalence E.equiv.functor i) = twistScalar k r i := by
  apply twistScalar_of_iso _ _ (SimpleClass.mapRepIso _ _)
  erw [← h, ← twistScalar_smul_id k r, Functor.map_smul, E.equiv.functor.map_id]
  rfl

omit [IsAlgClosed k] in
/-- The categorical S-matrix is functorial for the same bijection of simples. -/
theorem sMatrix_map (i j : SimpleClass C) :
    s.sMatrix k (SimpleClass.mapEquivalence E.equiv.functor i)
      (SimpleClass.mapEquivalence E.equiv.functor j) = r.sMatrix k i j :=
  TensorCategory.sMatrix_map k E.equiv.functor h i j

end CatLib.LinearBraidedEquivalence

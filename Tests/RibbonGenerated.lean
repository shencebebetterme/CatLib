/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:38:02 +08:00
-/
import CatLib.TensorCategory.Ribbon.SimpleGenerators
import CatLib.TensorCategory.Ribbon.Subcategory

/-! # Ribbon structures from a balancing on generators -/

open CatLib CategoryTheory MonoidalCategory Limits
noncomputable section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  (t : BraidingTwist C) (P : ObjectProperty C)

example (h : P ≤ t.ribbonObjects) :
    letI := RigidTensorClosure.rigid P
    RibbonStructure (RigidTensorClosure P).FullSubcategory :=
  t.ribbonGenerated P h

example {X Y : C} (hX : t.ribbonObjects X) (hY : t.ribbonObjects Y) :
    t.ribbonObjects ((ᘁX) ⊗ (Yᘁ)) :=
  t.ribbonObjects_tensor (t.ribbonObjects_dual hX).1 (t.ribbonObjects_dual hY).2

example [HasZeroMorphisms C] {I : Type*} (V : I → C) [HasBiproduct V]
    (h : ∀ i, t.ribbonObjects (V i)) {Y : C} (r : Retract Y (⨁ V)) :
    t.ribbonObjects Y :=
  t.ribbonObjects.prop_of_retract r (t.ribbonObjects_biproduct h)

example (X : C) [HasZeroMorphisms C] [HasBinaryBiproduct X X] (hX : P X) :
    RigidTensorClosure P (X ⊞ X) :=
  (RigidTensorClosure P).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X X)
    (.of_mem hX) (.of_mem hX)

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [IsTensorCategory k C]

example : Abelian t.RibbonObjects := inferInstance
example : TensorCategory k t.RibbonObjects := t.ribbonTensorCategory k
example : RibbonCategory t.RibbonObjects := t.ribbonCategory
example : IsTensorFunctor k t.ribbonObjects.ι := t.ribbonObjects_isTensorFunctor k

variable [IsAlgClosed k] (p : PivotalStructure C) (h : p.IsSpherical)

include h k in
example (X : C) [Simple X] (d : p.dim X ≠ 0) :
    (FusionCenter.pivotalBraidingTwist p).ribbonObjects X :=
  p.ribbonObjects_of_simple k h X d

include h k in
example :
    letI := RigidTensorClosure.rigid p.nonzeroSimples
    RibbonStructure (RigidTensorClosure p.nonzeroSimples).FullSubcategory :=
  p.ribbonGeneratedBySimples k h

#print axioms BraidingTwist.ribbonRestriction
#print axioms BraidingTwist.ribbonGenerated
#print axioms BraidingTwist.ribbonObjects_isTensorFunctor
#print axioms PivotalStructure.ribbonObjects_of_simple
#print axioms PivotalStructure.ribbonGeneratedBySimples
#print axioms PivotalStructure.ribbonGeneratedBySimples_trace

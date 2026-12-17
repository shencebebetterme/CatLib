/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:22:26 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Enveloping
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Enveloping
public import CatLib.TensorCategory.Module.EnvelopingCenter
public import CatLib.FusionCategory.Center.Abelian

/-! # The tensor unit of the bimodule bicategory

For the relative Deligne product the unit is the regular bimodule `C`.
An exterior pair `(X,Y)` acts on `M` as `(X ⊗ M) ⊗ Y`. Its module
endofunctors are the Drinfeld center (EGNO Proposition 7.13.8). The
identity bimodule functor corresponds to the simple central unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.BimCat
open CategoryTheory MonoidalCategory MonoidalOpposite DeligneTensorProduct InternalHochschild
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FusionCategory k C]
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory

/-- The regular bimodule with its two tensor actions. -/
abbrev regular : BimCat k C := TwoVect.Enveloping.regular k C

attribute [local instance] multifusionAction multifusionLinearModule
local notation "J" => ofMultifusionMatrix k C Cᴹᵒᵖ
local notation "R" => RegularEnvelopingAction.dualCenterEquivalence (C := C) J
  (multifusionRegularEnvelopingAction k C)

/-- Taking functional composition on endofunctors identifies the dual
of the regular bimodule with the center. -/
def regularDual : (EndMonoidal (regular k C))ᴹᵒᵖ ≌ Center C := R

instance : (regularDual k C).functor.Monoidal :=
  inferInstanceAs (R).functor.Monoidal

instance : (regularDual k C).functor.Additive := by
  change ((RegularEnvelopingAction.dualBimoduleEquivalence (C := C) J
    (multifusionRegularEnvelopingAction k C)).functor ⋙
      (BimoduleFunctor.regularCenterEquivalence C).inverse).Additive
  infer_instance

instance : (regularDual k C).functor.Linear k := by
  change (R).functor.Linear k
  infer_instance

/-- The category of endomorphisms of the regular bimodule, now with
the diagrammatic order of composition used in the bicategory. -/
def regularEnd : EndMonoidal (regular k C) ≌ Center C :=
  (mopEquiv _).trans (regularDual k C)

instance : (regularEnd k C).functor.Monoidal :=
  inferInstanceAs (unreversedFunctor ((regularDual k C).functor ⋙ mopFunctor (Center C))).Monoidal

instance : (regularEnd k C).functor.Additive := by
  change (mopFunctor (EndMonoidal (regular k C)) ⋙ (regularDual k C).functor).Additive
  infer_instance

instance : (regularEnd k C).functor.Linear k := by
  change (mopFunctor (EndMonoidal (regular k C)) ⋙ (regularDual k C).functor).Linear k
  infer_instance

private theorem simple_unit_of_reverse_equivalence {A D : Type*} [Category* A] [Category* D]
    [MonoidalCategory A] [MonoidalCategory D] [Limits.HasZeroMorphisms A]
    [Limits.HasZeroMorphisms D] (e : Aᴹᵒᵖ ≌ D) [e.functor.Monoidal] [Simple (𝟙_ D)] :
    Simple (𝟙_ A) := by
  let F := ((mopEquiv A).trans e).functor
  let : Simple (F.obj (𝟙_ A)) := Simple.of_iso (Functor.Monoidal.εIso e.functor).symm
  exact F.simple_of_simple_obj _

/-- Simplicity of the regular bimodule follows by evaluating its identity
at the tensor unit of the center. -/
theorem simple_regular : SimpleObject (regular k C) := by
  let := FusionCategory.simpleUnit k (C := C)
  exact simple_unit_of_reverse_equivalence (regularDual k C)

end CatLib.TwoCategory.BimCat

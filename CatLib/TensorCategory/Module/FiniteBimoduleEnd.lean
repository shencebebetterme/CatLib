/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:54:15 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeRightExact
public import CatLib.TensorCategory.Module.FiniteBimoduleCategory
public import CatLib.TensorCategory.Module.FiniteDual

/-! # Right exact endofunctors of a finite bimodule category

Present the bimodule endofunctors as left module endofunctors
centralizing right translations. The dual category is finite and
tensoring in it is separately right exact. Its rigidity would require
a projective action hypothesis, but the images of the right action
already have duals, which suffices for a finite relative center.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
  DualModuleCategory.abelian DualModuleCategory.finiteAbelian DualModuleCategory.tensorLeft_rightExact
  DualModuleCategory.tensorRight_rightExact
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)
local notation "A" => DualModuleCategory C M.carrier k

instance : PreservesFiniteColimits M.rightActionDual := by
  have h : ∀ {X Y : Dᴹᵒᵖ} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) M.rightActionDual := by
    intro X Y f
    apply DualModuleCategory.preservesCokernels_of_evaluation
    intro m
    exact LinearModuleCategory.rightExact_right (C := Dᴹᵒᵖ) (k := k) m
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

attribute [local instance] RelativeCenter.imageLeftDual RelativeCenter.imageRightDual

/-- The category of right exact bimodule endofunctors is finite abelian. -/
theorem finiteEnd : FiniteAbelianCategory k M.endCat :=
  RelativeCenter.finiteOfRightExact M.rightActionDual k

/-- Composition preserves finite colimits in either argument, even when
the original module category is not exact. -/
theorem endTensor_rightExact (X : M.endCat) :
    PreservesFiniteColimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorRight X) :=
  ⟨RelativeCenter.tensorLeft_rightExact M.rightActionDual X,
    RelativeCenter.tensorRight_rightExact M.rightActionDual X⟩

end CatLib.FiniteBimoduleCategory

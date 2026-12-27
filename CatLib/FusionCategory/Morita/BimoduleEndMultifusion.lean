/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:08:55 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleCenterEquivalence
public import CatLib.FusionCategory.MultifusionDual
public import CatLib.TensorCategory.DavydovYetter.Semisimplicity
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.Module.BimoduleFunctorLinear
public import CatLib.TensorCategory.Module.MultifusionSandwichFunctor

/-! # The multifusion category of bimodule endofunctors

The composition category of bimodule endofunctors is the relative center
of the right action in the left dual. Both sides of that action are
multifusion, so semisimplicity of the relative center applies. There is no
indecomposability assumption on the bimodule.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
universe u v w z
variable {k : Type*} [Field k]
    {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [MultifusionCategory k C] [MultifusionCategory k D] (M : FiniteSemisimpleBimoduleCategory.{z,w} k C D)
attribute [local instance] linearModule
local notation "P" => M.carrier
local notation "R" => M.rightActionDual
local notation "A" => DualModuleCategory C P k
local notation "B" => BimoduleFunctor C D P P

local instance rightAdd (X : D) : (MonoidalRightAction.actionRight P X).Additive :=
  rightExactFunctor_le_additiveFunctor P P _ (M.rightBy X).1

variable [IsAlgClosed k] [CharZero k]

/-- Bimodule endofunctors under functional composition form a multifusion category. -/
theorem multifusion_oppositeEnd : AdmitsMultifusion k Bᴹᵒᵖ := by
  let d := DualModuleCategory.multifusionOfSemisimple (C := C) k M.semisimple
  let := d.rigid
  let := d.abelian
  let := d.monoidalPreadditive
  let := MultifusionCategory.reverseTensor k D
  let := DavydovYetter.Bar.multifusion_center k R
  let := AdmitsMultifusion.ofExisting k (RelativeCenter R)
  let e := M.fromRelativeCenter.asEquivalence
  let : e.functor.Monoidal := show M.fromRelativeCenter.Monoidal from inferInstance
  let : e.functor.Additive := ⟨by intros; rfl⟩
  let : e.functor.Linear k := ⟨by intros; rfl⟩
  exact AdmitsMultifusion.of_equivalence k e

/-- Reversing the tensor order gives the same conclusion for diagrammatic
composition of bimodule endofunctors. -/
theorem multifusion_end : AdmitsMultifusion k B := by
  let d := M.multifusion_oppositeEnd
  let := d.rigid.some
  let := AdmitsMultifusion.withDuals k Bᴹᵒᵖ
  let := MultifusionCategory.reverseTensor k Bᴹᵒᵖ
  let := AdmitsMultifusion.ofExisting k (Bᴹᵒᵖ)ᴹᵒᵖ
  let e := mopMopEquivalence B
  let : e.functor.Additive := ⟨by intros; rfl⟩
  let : e.functor.Linear k := ⟨by intros; rfl⟩
  exact AdmitsMultifusion.of_equivalence k e

end CatLib.FiniteSemisimpleBimoduleCategory

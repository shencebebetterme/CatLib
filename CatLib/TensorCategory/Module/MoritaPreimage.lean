/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:13:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import CatLib.TensorCategory.Module.MoritaCompanion
public import CatLib.TensorCategory.Module.PrecompositionFaithful
public import CatLib.TensorCategory.Module.MoritaIntertwinerLinear

/-! # The inverse on module categories in EGNO 7.12.16

Put D = End_C(M) with diagrammatic composition and Q = Fun_C(M,C).
Given a D-module R the preimage is Fun_D(Q,R), acted on by C via
right tensoring on the values of Q. The action comparison of the
companion identifies the two ways of applying the construction twice.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open RightExactModuleFunctor
set_option backward.isDefEq.respectTransparency false
attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type v} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] (exactM : IsExactModuleAction C M)
    (faithful : IsFaithfulModuleCategory C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "X" => RightExactModuleFunctor D Q D k
local notation "E" => (DualModuleCategory D Q k)ᴹᵒᵖ
local notation "A" => moritaSecondDual k C M
local notation "K" => moritaSecondDual k D Q

variable (R : Type w) [Category.{v} R] [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
  [MonoidalLeftAction (DualModuleCategory C M k)ᴹᵒᵖ R]
  (linR : letI := reverseFiniteMultitensorOfExact k exactM
          LinearModuleCategory (DualModuleCategory C M k)ᴹᵒᵖ R k)
  (exactR : IsExactModuleAction (DualModuleCategory C M k)ᴹᵒᵖ R)

local notation "Y" => RightExactModuleFunctor D Q R k

set_option maxHeartbeats 2500000 in
include faithful linR exactR in
/-- The inverse module category is finite, linear and exact. -/
theorem moritaPreimage :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
    letI := (regularMoritaImage k exactM).1
    letI := (regularMoritaImage k exactM).2.1
    letI : LinearModuleCategory D R k := linR
    letI := RestrictAction.action (A) Y
    FiniteAbelianCategory k Y ∧ LinearModuleCategory C Y k ∧ IsExactModuleAction C Y := by
  let := reverseFiniteMultitensorOfExact k exactM
  let : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
  obtain ⟨finQ, linQ, exQ, hfQ⟩ := regularMoritaImage k exactM
  let : LinearModuleCategory D R k := linR
  let := reverseFiniteMultitensorOfExact k exQ
  let := moritaSecondDual_isEquivalence k C M exactM faithful
  obtain ⟨finY, linY, exY⟩ := moritaImage k exQ exactR
  exact ⟨finY, RestrictAction.linear (M := Y) (A) k, RestrictAction.exact (A) exY⟩

end CatLib.DualModuleCategory

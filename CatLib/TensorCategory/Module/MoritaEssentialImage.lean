/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:13:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaCompanionIntertwiner
public import CatLib.TensorCategory.Module.MoritaPreimage
public import CatLib.TensorCategory.Module.MoritaCoherence

/-! # Essential surjectivity on module categories (EGNO 7.12.16)

First recover R by the Hom equivalence for the faithful dual module Q.
Then change the acting category along the second-dual comparison and
the source along the companion equivalence. The intertwiner ensures
that the resulting equivalence is D-linear.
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

set_option maxHeartbeats 3000000 in
/-- Every finite exact module over the reversed dual occurs in the image
of the specified 2-functor, up to module equivalence. -/
def moritaObjectEquivalence :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
    letI := (regularMoritaImage k exactM).1
    letI := (regularMoritaImage k exactM).2.1
    letI : LinearModuleCategory D R k := linR
    letI := RestrictAction.action (A) Y
    ModuleEquivalence D R (RightExactModuleFunctor C M Y k) := by
  let d := reverseFiniteMultitensorOfExact k exactM
  letI : RigidCategory D := d.rigid
  obtain ⟨finQ, linQ, exQ, hfQ⟩ := regularMoritaImage k exactM
  letI : LinearModuleCategory D R k := linR
  letI := regularLinearModuleCategory (C := D) k
  letI := RestrictAction.action (A) X
  letI := RestrictAction.action (A) Y
  letI := moritaSecondDual_isEquivalence k C M exactM faithful
  letI := moritaCompanion_isEquivalence k exactM faithful
  let J : RightExactModuleFunctor C M X k :=
    ⟨moritaCompanionModule k exactM,
      inferInstanceAs (PreservesFiniteColimits (moritaCompanion k exactM)),
      moritaCompanion_mapLinear k exactM⟩
  let T := moritaYonedaEquivalence k Q exQ exactR hfQ
  let U := MoritaIntertwiner.comparisonEquivalence (A) Y (K) J
    (moritaCompanionIntertwiner k exactM) (moritaCompanion_isEquivalence k exactM faithful)
  letI := RestrictAction.action (K) (RightExactModuleFunctor E X Y k)
  exact T.trans U

set_option maxHeartbeats 2500000 in
include faithful linR exactR in
/-- The object part of essential surjectivity, with the finiteness,
linearity and exactness of the preimage made explicit. -/
theorem moritaEssentiallySurjective :
    letI := reverseFiniteMultitensorOfExact k exactM
    ∃ (N : Type (max u v w)) (_ : Category.{max u v} N) (_ : Abelian N) (_ : Linear k N)
      (_ : MonoidalLeftAction C N), FiniteAbelianCategory k N ∧ LinearModuleCategory C N k ∧
      IsExactModuleAction C N ∧ Nonempty (ModuleEquivalence D R (RightExactModuleFunctor C M N k)) := by
  let := reverseFiniteMultitensorOfExact k exactM
  let : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
  obtain ⟨finQ, linQ, exQ, hfQ⟩ := regularMoritaImage k exactM
  let : LinearModuleCategory D R k := linR
  let := RestrictAction.action (A) Y
  obtain ⟨h₁, h₂, h₃⟩ := moritaPreimage k exactM faithful R linR exactR
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, h₁, h₂, h₃,
    ⟨moritaObjectEquivalence k exactM faithful R linR exactR⟩⟩

end CatLib.DualModuleCategory

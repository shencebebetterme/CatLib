/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwistedTrace
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.HomSwap
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.JointTrace
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.MixedTrace
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.JointExceptional
public import CatLib.FusionCategory.ModuleCoinduction.Joint

/-! # A fixed rank-two module forces the simultaneous Gram

Assume the module has an equivalence to its restriction by the diagram
reflection. Form simultaneous module functors between the original and
restricted module, commuting with evaluation by the dual. Coinduction
on either side provides two families in the same category. Their joint
Gram would factor over the nonnegative integers, which is impossible.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory SemisimpleModuleModel ModuleCoinduction Actions
open scoped BimoduleFlip
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (M : SemisimpleModuleModel.{0} ℂ C)
    (F : C ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
local notation "R" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local notation "N" => SemisimpleModuleModel.carrier (M.restrict F)
attribute [local instance] Twisted.right Twisted.bimodule mixedAbelian

/-- Work directly in the tensor order of right translations. -/
@[instance_reducible] def evaluationFusion : FusionCategory ℂ R := by
  let := mixedFusion M
  let := (mixedFusion M).rigid
  let E := (mopMopEquivalence R).symm
  let : E.functor.Monoidal := inferInstanceAs (mopMopEquivalence R).inverse.Monoidal
  let : E.functor.Additive :=
    inferInstanceAs (mopFunctor R ⋙ mopFunctor Rᴹᵒᵖ).Additive
  let : E.functor.Linear ℂ :=
    inferInstanceAs ((mopFunctor R ⋙ mopFunctor Rᴹᵒᵖ).Linear ℂ)
  exact FusionCategory.ofMonoidalEquivalence ℂ E

attribute [local instance] evaluationFusion

local instance rightReverse : FusionCategory ℂ Rᴹᵒᵖ :=
  FusionCategory.reverseTensor (C := R) (k := ℂ)

local instance rightActionSource : MonoidalLeftAction Rᴹᵒᵖ M.carrier :=
  monoidalOppositeLeftAction R M.carrier
local instance rightActionTarget : MonoidalLeftAction Rᴹᵒᵖ N :=
  monoidalOppositeLeftAction R N

local instance evaluationLinear : LinearModuleCategory Rᴹᵒᵖ M.carrier ℂ := by
  let := finite_model M
  have ex : IsExactModuleAction C M.carrier :=
    fun _ _ _ => projective_of_semisimple M.semisimple _
  have c := DualModuleCategory.linearModuleCategory ℂ ex
  exact {
    additive_left Y := evaluationRight_additive ℂ C M.carrier Y.unmop
    linear_left Y := evaluationRight_linear ℂ C M.carrier Y.unmop
    linear_right m := c.linear_right m
    leftExact_right m := c.leftExact_right m
    rightExact_right m := c.rightExact_right m }

local instance evaluationLinearRestrict : LinearModuleCategory Rᴹᵒᵖ N ℂ := evaluationLinear M

local instance jointRightAdditive (Y : R) : (MonoidalRightAction.actionRight N Y).Additive :=
  evaluationRight_additive ℂ C M.carrier Y
local instance jointRightLinear (Y : R) : (MonoidalRightAction.actionRight N Y).Linear ℂ :=
  evaluationRight_linear ℂ C M.carrier Y


theorem no_twisted_equivalence (H : HeckeRules C) (h : HeckeCenter C)
    (swap : H.Reverses F) (hm : H.Lifts M .r2)
    (U : ModuleEquivalence C M.carrier N) : False := by
  let := finite_model M
  let := finite_model (M.restrict F)
  let := M.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  let := (evaluationFusion M).rigid
  let := Fintype.ofEquiv (Fin 24) H.e
  obtain ⟨e,table,dims⟩ := h.joint_exceptional H hm
  let := Fintype.ofEquiv (Fin 7) (e.trans (SimpleClass.equivOfEquivalence (mopEquiv R)))
  let X : Fin 24 → ModuleFunctor Rᴹᵒᵖ M.carrier N :=
    fun i => leftRow M (H.e i).rep
  let Y (j : Fin 7) := (e j).rep.obj.comp U.toModuleFunctor
  let (i : Fin 24) : (X i).toFunctor.Additive :=
    inferInstanceAs (actionLeft M.carrier (H.e i).rep).Additive
  let (i : Fin 24) : (X i).toFunctor.Linear ℂ :=
    inferInstanceAs ((actionLeft M.carrier (H.e i).rep).Linear ℂ)
  let : U.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let (j : Fin 7) : (Y j).toFunctor.Additive := by
    let : (e j).rep.obj.toFunctor.Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ (e j).rep.property.1
    exact inferInstanceAs ((e j).rep.obj.toFunctor ⋙ U.toFunctor).Additive
  let (j : Fin 7) : (Y j).toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ (Y j)
  let Z : TwistedGram.Label → BimoduleFunctor C R M.carrier N :=
    Sum.elim (fun i => biCoind C R (X i)) (fun j => biCoindRight C R (Y j))
  obtain ⟨n,P,p⟩ := Twisted.gram F M Z
  have transpose (i j : TwistedGram.Label) :
      ∑ t, P i t * P j t = Module.finrank ℂ (Z j ⟶ Z i) := by
    rw [p]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  obtain ⟨τ,choice,dual⟩ := joint_D_trace M F U e table
  apply TwistedGram.obstruction P τ choice
  · intro i j
    refine (transpose _ _).trans ?_
    refine (left_gram C R (hom_swap_right M F) (X j) M.semisimple H.e (X i)).trans ?_
    exact H.joint_C_trace M F swap i j
  · intro i j
    refine (transpose _ _).trans ?_
    refine (right_gram C R (Y j) (hom_swap_left M F) M.semisimple e (Y i)).trans ?_
    exact dual i j
  · intro i j
    refine (transpose _ _).trans ?_
    refine (mixed_gram C R (Y j) (hom_swap_right M F) (X i)).trans ?_
    exact joint_mixed_trace M F U e H swap hm dims i j

end CatLib.MoritaClassification.HeckeRules

namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory

/-- Theorem 7.2 from the simultaneous Gram. No comparison for the square
of the reflection or modular data for a crossed product are needed. -/
theorem restrict_ne_joint {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C) (F : C ⥤ C)
    [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] (swap : H.Reverses F)
    {M : SemisimpleModuleModel.{0} ℂ C} (hm : H.Lifts M .r2) :
    moduleClass M ≠ moduleClass (M.restrict F) := by
  intro eq
  obtain ⟨U⟩ := (moduleClass_eq (M := M) (N := M.restrict F)).mp eq
  exact HeckeRules.no_twisted_equivalence M F H h swap hm U

end CatLib.MoritaClassification.HeckeCenter

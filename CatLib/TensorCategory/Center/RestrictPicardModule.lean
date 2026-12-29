/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:39:30 +08:00
-/
module

public import CatLib.TensorCategory.Center.RestrictedCentralAction
public import CatLib.TensorCategory.Center.PositiveActionSquare

/-! # Restricting an exact Picard module along a braided equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
open SectionTransport
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C D : Type u} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [BraidedCategory C] [BraidedCategory D]
    (M : PicardModule k D) (e : C ⥤ D) [e.Braided] [e.IsEquivalence] [e.Linear k] [e.Additive]

/-- The action on this module is X ⋅ m = e(X) ⋅ m. -/
def pull : PicardModule k C := by
  let := RestrictAction.action e M.carrier
  let := RestrictAction.linear (M := M.carrier) e k
  have p := CentralRestriction.positive_equivalence e M.positiveTest
  have a := RestrictAction.exact e M.exactAction
  exact ⟨M.carrier,a,(PositiveAction.dual p).indecomposable_of_finiteTensor a,
    (inductions_iff k C _).mp p⟩

set_option quotPrecheck false
local notation "D₀" => DualModuleCategory D M.carrier k
local notation "D₁" => DualModuleCategory C (M.pull e).carrier k

abbrev pullDual : (D₀) ⥤ (D₁) :=
  reversedFunctor (RestrictAction.restrictionExact e M.carrier M.carrier k)

instance pullDual_equivalence : (M.pullDual e).IsEquivalence := by
  let := RestrictAction.restrictionExact_isEquivalence e M.carrier M.carrier k
  exact (reversedEquivalence (RestrictAction.restrictionExact e M.carrier M.carrier k).asEquivalence).isEquivalence_functor

local notation "Q" => M.morita.transport.equiv.functor ⋙ rightForget D
local notation "Q'" => (M.pull e).morita.transport.equiv.functor ⋙ rightForget C
local notation "I" => positiveInduction k D M.carrier
local notation "T" => M.pullDual e
local notation "Zf" => mapEquivalence e

theorem pull_square :
    MonoidallyIsomorphic ((Zf) ⋙ Q) ((Q') ⋙ e) := by
  let := M.positiveTest
  have a := CentralRestriction.restricted (M := M.carrier) (k := k) e
  have b := CentralRestriction.positive (M := M.carrier) (k := k) e
  apply MonoidallyIsomorphic.cancel ((I) ⋙ T)
  exact (assoc _ _ _).trans <|
    ((assoc (Q) (I) (T)).symm.whiskerLeft _).trans <|
    (((positive_square M).symm.whiskerRight (T)).whiskerLeft _).trans <|
    a.symm.trans <| (positive_square (M.pull e)).trans <|
    (b.whiskerLeft (Q')).trans (assoc _ _ _).symm

end CatLib.PicardModule

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:06:21 +08:00
-/
import papers.P1960_Watts_AdditiveFunctors.Main

/-! # Reconstruct Hom on both sides, with the output scalar action -/

noncomputable section
open CatLib
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {R S : Type u} [Ring R] [Ring S]
open Watts

-- No additivity instance supplied.
example (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
    [PreservesFiniteLimits F] [∀ I : Type u, PreservesLimitsOfShape (Discrete I) F] :
    ∃ (B : ModuleCat.{u} R) (ρ : S →+* (End B)ᵐᵒᵖ), Nonempty (F ≅ homFrom B ρ) :=
  (covariant F).mp ⟨inferInstance,fun _ => inferInstance⟩

example (G : (ModuleCat.{u} R)ᵒᵖ ⥤ ModuleCat.{u} S) [G.Additive] (h : Watts.Continuous G)
    (X : ModuleCat.{u} R) (x : G.obj (op X)) (y : X) (s : S) :
    (show X ⟶ bimodule G from (moduleIso G h).hom.app (op X) (s • x)) y =
      scale G s (G.map (ModuleEilenbergWatts.element y).op x) := by
  rw [moduleIso_apply]
  exact map_smul (G.map (ModuleEilenbergWatts.element y).op).hom s x

example (G : (ModuleCat.{u} R)ᵒᵖ ⥤ AddCommGrpCat.{u}) (h : Watts.Continuous G) :
    ∃ B : ModuleCat.{u} R, Nonempty (G ≅ preadditiveYoneda.obj B) :=
  (groupsOp G).mp h

#print axioms Watts.Continuous
#print axioms Watts.continuous_iff
#print axioms Watts.right_iff
#print axioms Watts.module_right_iff
#print axioms Watts.op_right_iff
#print axioms Watts.Continuous.additive
#print axioms Watts.evalOne
#print axioms Watts.evalOne_rmul
#print axioms Watts.homFrom_smul
#print axioms Watts.homFrom_continuous
#print axioms Watts.homFromEquiv_apply
#print axioms Watts.homFromIso
#print axioms Watts.homFrom_iff
#print axioms Watts.covariant
#print axioms Watts.homTo_smul
#print axioms Watts.homTo_continuous
#print axioms Watts.leftAction
#print axioms Watts.homToIso
#print axioms Watts.homTo_iff
#print axioms Watts.contravariant
#print axioms Watts.groups
#print axioms Watts.groupsOp
#print axioms Watts.inputAction
#print axioms Watts.coefficient
#print axioms Watts.coefficient_smul
#print axioms Watts.coefficientEquiv
#print axioms Watts.represent_apply
#print axioms Watts.represent_iff
#print axioms Watts.bimodule
#print axioms Watts.outputAction
#print axioms Watts.moduleIso
#print axioms Watts.moduleIso_apply
#print axioms Watts.moduleIso_iff

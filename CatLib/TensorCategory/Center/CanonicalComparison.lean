/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:49:21 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomReverse
public import CatLib.TensorCategory.Module.RegularBimoduleCenterLinear

/-! # Applying the reverse internal Hom comparison at the unit (EGNO 7.16.5(i))

The tensor multiplication in a presentation of the enveloping action is
the orbit of the unit. To use the two-action model of 7.13.8, the only
comparison needed is an equivalence of endofunctors over evaluation at
the unit. It need not be a *monoidal* comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {E C : Type*} [Category* E] [FiniteMultitensorCategory k E]
    [Category* C] [FiniteMultitensorCategory k C] [MonoidalLeftAction E C]
    [LinearModuleCategory E C k] (h : IsExactModuleAction E C)
    {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)
    {A : E} (a : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)

local notation "D" => DualModuleCategory E C k
local notation "B" => (BimoduleFunctor C C C C)ᴹᵒᵖ

/-- Apply (7.38) to the unit using the identification of the dual action
with the action of the center. The comparison works for every choice of A and I. -/
def inductionUnitIsoOfDual (e : D ≌ Center C)
    (u : e.functor ⋙ Center.forget C ≅ actionRight D (𝟙_ C)) :
    (I.obj (𝟙_ C)).1 ≅ (ᘁA : E) ⊙ₗ (𝟙_ C) := by
  let := dualRigid k h
  let b : ModuleInternalHom D (𝟙_ C) (𝟙_ C) (e.inverse.obj (I.obj (𝟙_ C))) :=
    ((e.toAdjunction.comp adj).ofNatIsoLeft u).representableBy _
  exact (Center.forget C).mapIso (e.counitIso.app (I.obj (𝟙_ C))).symm ≪≫
    u.app _ ≪≫ reverseInternalHomComparison k h a b

/-- Equation (7.53) in a presentation of the regular bimodule by a single
acting category. The regular center equivalence itself is supplied by 7.13.8. -/
def inductionUnitIso (e : D ≌ B)
    (u : e.functor ⋙ BimoduleFunctor.evaluateUnit C ≅ actionRight D (𝟙_ C)) :
    (I.obj (𝟙_ C)).1 ≅ (ᘁA : E) ⊙ₗ (𝟙_ C) := by
  let r := BimoduleFunctor.regularCenterEquivalence C
  let t : r.inverse ⋙ Center.forget C ≅ BimoduleFunctor.evaluateUnit C :=
    Functor.isoWhiskerLeft r.inverse (BimoduleFunctor.regularCenterForgetIso C).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight r.counitIso (BimoduleFunctor.evaluateUnit C) ≪≫ Functor.leftUnitor _
  exact inductionUnitIsoOfDual k h adj a (e.trans r.symm)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor t ≪≫ u)

end CatLib.CentralEnd

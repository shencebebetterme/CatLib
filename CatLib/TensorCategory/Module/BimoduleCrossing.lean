/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:52:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePairPresentation
public import CatLib.TensorCategory.Module.ActionRelativeCenter
public import CatLib.TensorCategory.Module.BimoduleFunctors

/-! # Bimodule functors as crossings with the two actions

The mixed lineator diagram is the naturality square for the interchange
of the actions. Thus crossings with ordered pairs of translations recover
both lineators, with no semisimplicity hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open RelativeHalfBraiding
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3600

variable (C D M : Type*) [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M]
local notation "L" => curriedActionMop C M
local notation "R" => curriedActionMop Dᴹᵒᵖ M
local notation "R₀" => MonoidalRightAction.actionRight M

/-- Interchange of the left and right actions of a bimodule category. -/
def BimoduleCategory.pairInterchange : PairInterchange (L) (R) where
  swap X Y := (NatIso.ofComponents (fun m => μₗIso (R₀ Y.unmop) X m)
    (fun f => μₗ_naturality_right (R₀ Y.unmop) X f)).mop
  left_unit Y := by
    apply Quiver.Hom.unmop_inj
    ext m
    change (λₗ[C] (m ⊙ᵣ Y.unmop)).inv ≫ μₗ (R₀ Y.unmop) _ _ =
      𝟙 _ ≫ 𝟙 _ ≫ ((λₗ[C] m).inv ⊵ᵣ Y.unmop)
    rw [Category.id_comp, Category.id_comp]
    exact μₗ_unitality_inv (R₀ Y.unmop) m
  right_unit X := by
    apply Quiver.Hom.unmop_inj
    ext m
    change (X ⊴ₗ (ρᵣ[D] m).inv) ≫ μₗ (R₀ (𝟙_ D)) _ _ = 𝟙 _ ≫ 𝟙 _ ≫ (ρᵣ[D] _).inv
    apply (cancel_mono (ρᵣ[D] (X ⊙ₗ m)).hom).mp
    rw [Category.assoc, BimoduleCategory.unit, ← actionHomRight_comp]
    simp

namespace BimoduleCategory
variable {C D M}
local notation "I" => pairInterchange C D M
local notation "B" => BimoduleFunctor C D M M
variable {H : M ⥤ M}

theorem swap_iff (a : RelativeHalfBraiding (L) (mop H))
    (b : RelativeHalfBraiding (R) (mop H)) (X : C) (Y : Dᴹᵒᵖ) :
    CrossingSquare (crossTests (a.β X) (b.β Y)) (crossTests (b.β Y) (a.β X)) ((I).swap X Y).hom ↔
    ∀ m, μₗ (R₀ Y.unmop) X (H.obj m) ≫ (a.actionIso X m).inv ⊵ᵣ Y.unmop ≫
      (b.actionIso Y (X ⊙ₗ m)).inv =
        X ⊴ₗ (b.actionIso Y m).inv ≫ (a.actionIso X (m ⊙ᵣ Y.unmop)).inv ≫
          H.map (μₗ (R₀ Y.unmop) X m) := by
  let u := crossTests (a.β X) (b.β Y)
  let v := crossTests (b.β Y) (a.β X)
  let t := ((I).swap X Y).hom
  have eq : CrossingSquare u v t ↔
      t ▷ mop H ≫ v.inv = u.inv ≫ mop H ◁ t := by
    unfold CrossingSquare
    conv_rhs => rw [← cancel_epi u.hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, Iso.comp_inv_eq, eq_comm]
  rw [eq]
  have val (m : M) :
      (t ▷ mop H ≫ v.inv).unmop.app m = (u.inv ≫ mop H ◁ t).unmop.app m ↔
      μₗ (R₀ Y.unmop) X (H.obj m) ≫ (a.actionIso X m).inv ⊵ᵣ Y.unmop ≫
        (b.actionIso Y (X ⊙ₗ m)).inv =
          X ⊴ₗ (b.actionIso Y m).inv ≫ (a.actionIso X (m ⊙ᵣ Y.unmop)).inv ≫
            H.map (μₗ (R₀ Y.unmop) X m) := by
    change (μₗ (R₀ Y.unmop) X (H.obj m) ≫
      (((𝟙 _ ≫ (a.actionIso X m).inv ⊵ᵣ Y.unmop) ≫ 𝟙 _) ≫
        (b.actionIso Y (X ⊙ₗ m)).inv) ≫ 𝟙 _ =
      ((((𝟙 _ ≫ X ⊴ₗ (b.actionIso Y m).inv) ≫ 𝟙 _) ≫
        (a.actionIso X (m ⊙ᵣ Y.unmop)).inv) ≫ 𝟙 _) ≫ H.map (μₗ (R₀ Y.unmop) X m)) ↔ _
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
  constructor
  · exact fun h m => (val m).mp (congrArg (fun f => f.unmop.app m) h)
  · exact fun h => Quiver.Hom.unmop_inj (NatTrans.ext (funext fun m => (val m).mpr (h m)))

/-- Split a joint crossing to recover a bimodule endofunctor. -/
def toBimodule (d : (I).Crossing (mop H)) : B where
  toModuleFunctor := d.left.moduleFunctor
  rightLinear := d.right.moduleFunctor.linear
  interchange X m Y := (swap_iff d.left d.right X (mop Y)).mp (d.swap X (mop Y)) m

/-- Assemble the crossing of a bimodule functor with each pair of translations. -/
def ofBimodule (U : B) : (I).Crossing (mop U.toFunctor) :=
  PairInterchange.Crossing.ofFactors (I) (ModuleFunctor.actionCrossing C M U.toModuleFunctor)
    (ModuleFunctor.actionCrossing Dᴹᵒᵖ M U.asRight)
    (fun X Y => (swap_iff _ _ X Y).mpr (fun m => U.interchange X m Y.unmop))

end BimoduleCategory
end CatLib

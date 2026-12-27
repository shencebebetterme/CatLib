/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:01:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCharge
public import CatLib.TensorCategory.Module.BalancedCharge

/-! # The positive sign of the Picard comparison

The interchange of the two actions in a positive Picard model determines
the braiding, including its orientation. Transport back to the given
sector and apply the middle balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u z
namespace PicardModule
variable {k : Type u} [Field k] {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {M : Type (max z u)} [Category.{u} M]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleCategory C C M]
    {A : PicardModule k C} (J : BimoduleCategoryEquivalence C C M A.fusionBimodule.carrier)
local notation "F" => J.functor.toFunctor

theorem through_action (X Y : C) (m : M) :
    (through J X (Y ⊙ₗ m)).hom =
      (centralActionIso ((Center.ofBraided C).obj X) Y m).hom ≫
        Y ⊴ₗ (through J X m).hom ≫ μₗ (MonoidalRightAction.actionRight M X) Y m := by
  let : (F).IsEquivalence := J.toEquivalence.isEquivalence_functor
  apply (F).map_injective
  apply (cancel_epi (μₗ F X (Y ⊙ₗ m))).mp
  apply (cancel_epi (Y := X ⊙ₗ (F).obj (Y ⊙ₗ m)) (X ⊴ₗ μₗ F Y m)).mp
  let Z := (Center.ofBraided C).obj X
  simp only [Functor.map_comp]
  erw [through_spec,← centralActionIso_lineator_assoc Z Y (F) m,
    ← μₗ_naturality_right_assoc,← actionHomRight_comp_assoc,through_spec,
    ← J.functor.interchange Y m X]
  change _ = (centralActionIso Z Y ((F).obj m)).hom ≫
    (centralActionIso Z Y ((F).obj m)).inv ≫ _
  rw [Iso.hom_inv_id_assoc]
  rfl

end PicardModule

namespace BalancedBifunctor.OuterActions
variable {C M N L : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [Category* L]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleCategory C C M]
    [MonoidalLeftAction C N] [MonoidalRightAction C N] [BimoduleCategory C C N]
    [MonoidalLeftAction C L] [MonoidalRightAction C L] [BimoduleCategory C C L]
    {T : BalancedBifunctor C M N L} (l : T.OuterActions C C)

/-- Moving the inner action through an outer action produces the
original crossing of their labels, after applying the balancing. -/
theorem carry_interchange (Z : Center C) (Y : C) (m : M) (n : N)
    (f : Z.1 ⊙ₗ m ⟶ m ⊙ᵣ Z.1) (g : Z.1 ⊙ₗ Y ⊙ₗ m ⟶ (Y ⊙ₗ m) ⊙ᵣ Z.1)
    (w : g = (centralActionIso Z Y m).hom ≫ Y ⊴ₗ f ≫
      μₗ (MonoidalRightAction.actionRight M Z.1) Y m) :
    (centralActionIso Z Y (T.toFunctor.obj (m,n))).hom ≫ Y ⊴ₗ l.carry n f ≫
        (l.leftIso Y m (Z.1 ⊙ₗ n)).hom =
      Z.1 ⊴ₗ (l.leftIso Y m n).hom ≫ l.carry n g := by
  let := l.leftLinear n
  simp only [carry,w,Functor.map_comp,actionHomRight_comp,Category.assoc]
  erw [← l.balance_left Y m Z.1 n,μₗ_naturality_right_assoc,
    centralActionIso_lineator_assoc Z Y (T.first n) m]
  rfl

end BalancedBifunctor.OuterActions
end CatLib

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:52:47 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.TensorCategory.Module.MiddleAssociator

/-! # Bimodule functors with an explicit right lineator

Right linearity for the original action and left linearity for the
reversed monoidal category give the same interchange law. Passing to
inverse lineators recovers the comparison with the middle associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LeftLinear Functor.OplaxLeftLinear
open Functor.LaxRightLinear Functor.RightLinear Functor.OplaxRightLinear
open BimoduleCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N]
  [BimoduleCategory C D M] [BimoduleCategory C D N]

section
variable (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D]

/-- The two interchange squares are inverse isomorphisms. -/
theorem middle_iff (X : C) (m : M) (Y : D) :
    F.map (middleAssocIso X m Y).hom ≫ δₗ F X (m ⊙ᵣ Y) ≫ (X ⊴ₗ δᵣ F m Y) =
      δᵣ F (X ⊙ₗ m) Y ≫ (δₗ F X m ⊵ᵣ Y) ≫ (middleAssocIso X (F.obj m) Y).hom ↔
    μₗ (MonoidalRightAction.actionRight N Y) X (F.obj m) ≫
      (μₗ F X m ⊵ᵣ Y) ≫ μᵣ F (X ⊙ₗ m) Y =
      X ⊴ₗ μᵣ F m Y ≫ μₗ F X (m ⊙ᵣ Y) ≫
        F.map (μₗ (MonoidalRightAction.actionRight M Y) X m) := by
  let u := μₗIso (MonoidalRightAction.actionRight N Y) X (F.obj m) ≪≫
    (MonoidalRightAction.actionRight N Y).mapIso (μₗIso F X m) ≪≫ μᵣIso F (X ⊙ₗ m) Y
  let v := (MonoidalLeftAction.actionLeft N X).mapIso (μᵣIso F m Y) ≪≫
    μₗIso F X (m ⊙ᵣ Y) ≪≫ F.mapIso (μₗIso (MonoidalRightAction.actionRight M Y) X m)
  change _ ↔ u.hom = v.hom
  rw [← Iso.inv_eq_inv,eq_comm (a := u.inv)]
  simp only [u,v,Iso.trans_inv,Functor.mapIso_inv,Category.assoc]
  rfl

/-- The forward-lineator convention of DSPS Definition 2.2.7 gives
the same compatibility condition as the inverse-lineator square. -/
theorem middle_hom_iff (X : C) (m : M) (Y : D) :
    (μₗ F X m ⊵ᵣ Y) ≫ μᵣ F (X ⊙ₗ m) Y ≫ F.map (middleAssocIso X m Y).hom =
      (middleAssocIso X (F.obj m) Y).hom ≫ (X ⊴ₗ μᵣ F m Y) ≫ μₗ F X (m ⊙ᵣ Y) ↔
    F.map (middleAssocIso X m Y).hom ≫ δₗ F X (m ⊙ᵣ Y) ≫ (X ⊴ₗ δᵣ F m Y) =
      δᵣ F (X ⊙ₗ m) Y ≫ (δₗ F X m ⊵ᵣ Y) ≫ (middleAssocIso X (F.obj m) Y).hom := by
  rw [middle_iff F, ← Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc]
  rw [← Functor.mapIso_hom, ← Iso.eq_comp_inv, Category.assoc, Category.assoc]
  rfl

/-- Give a bimodule functor by commuting with the left and right actions
in their original directions. This keeps the underlying functor unchanged. -/
def ofRightLinear
    (middle : ∀ (X : C) (m : M) (Y : D),
      F.map (middleAssocIso X m Y).hom ≫ δₗ F X (m ⊙ᵣ Y) ≫ (X ⊴ₗ δᵣ F m Y) =
        δᵣ F (X ⊙ₗ m) Y ≫ (δₗ F X m ⊵ᵣ Y) ≫ (middleAssocIso X (F.obj m) Y).hom) :
    BimoduleFunctor C D M N where
  toFunctor := F
  rightLinear := (ModuleFunctor.ofRightLinear D F).linear
  interchange X m Y := (middle_iff F X m Y).mp (middle X m Y)

end

/-- Every bimodule functor satisfies the middle associator comparison
with the right lineator obtained from the opposite action. -/
theorem middle (F : BimoduleFunctor C D M N) (X : C) (m : M) (Y : D) :
    letI : F.toFunctor.RightLinear D := F.asRight.toRightLinear
    F.toFunctor.map (middleAssocIso X m Y).hom ≫ δₗ F.toFunctor X (m ⊙ᵣ Y) ≫
      (X ⊴ₗ δᵣ F.toFunctor m Y) =
    δᵣ F.toFunctor (X ⊙ₗ m) Y ≫ (δₗ F.toFunctor X m ⊵ᵣ Y) ≫
      (middleAssocIso X (F.toFunctor.obj m) Y).hom :=
  letI : F.toFunctor.RightLinear D := F.asRight.toRightLinear
  (middle_iff F.toFunctor X m Y).mpr (F.interchange X m Y)

@[simp] theorem ofRightLinear_middle (F : BimoduleFunctor C D M N) :
    letI : F.toFunctor.RightLinear D := F.asRight.toRightLinear
    ofRightLinear F.toFunctor F.middle = F := by
  rfl

end CatLib.BimoduleFunctor

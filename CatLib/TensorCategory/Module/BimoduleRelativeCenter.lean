/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:53:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionRelativeCenter
public import CatLib.TensorCategory.Module.BimoduleEndofunctor

/-! # Bimodule endofunctors as a relative center

For an arbitrary bimodule category the right translations are left module
functors. A half-braiding with those translations is exactly a right
lineator whose components respect the left action. The construction uses
all module functors, with no abelian, rigidity or exactness assumptions.

Composition is in functional order, so the tensor product of `F` and `G`
sends `m` to `F(G(m))`. This accounts for both monoidal opposites below.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  endofunctorMonoidalCategory

variable (C D M : Type*) [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [b : BimoduleCategory C D M]

/-- Right translations, in functional order, as left module endofunctors. -/
abbrev reversedTranslations : Dᴹᵒᵖ ⥤ (ModuleFunctor C M M)ᴹᵒᵖ :=
  reversedFunctor b.rightTranslations

local notation "R" => reversedTranslations C D M
local notation "B" => BimoduleFunctor C D M M

/-- Forget the left linearity of a crossing. It now compares ordinary
endofunctors and provides a right module structure by the action-center construction. -/
def rightActionCrossing (Z : RelativeCenter R) :
    RelativeHalfBraiding (curriedActionMop Dᴹᵒᵖ M) (mop Z.1.unmop.toFunctor) where
  β Y := (ModuleFunctor.forget.mapIso (Z.2.β Y).unmop).mop
  naturality f := by
    apply Quiver.Hom.unmop_inj
    ext m
    exact congrArg (fun t => t.unmop.hom.app m) (Z.2.naturality f)
  monoidal Y W := by
    apply Quiver.Hom.unmop_inj
    ext m
    exact congrArg (fun t => t.unmop.hom.app m) (Z.2.monoidal Y W)

/-- The interchange law is precisely the left linearity of the inverse crossing. -/
def ofRelativeCenter (Z : RelativeCenter R) : B where
  toModuleFunctor := Z.1.unmop
  rightLinear := (rightActionCrossing C D M Z).moduleFunctor.linear
  interchange X m Y := by
    have h := (Z.2.β (mop Y)).inv.unmop.comm X m
    change (_ ≫ _) ≫ _ = _ at h
    rw [Category.assoc] at h
    exact h

/-- Intertwining the relative crossings gives the right lineator square. -/
def ofRelativeCenterMap {X Y : RelativeCenter R} (f : X ⟶ Y) :
    ofRelativeCenter C D M X ⟶ ofRelativeCenter C D M Y where
  hom := f.f.unmop.hom
  left := f.f.unmop.comm
  right Z m := by
    have a : (X.2.β Z).inv ≫ f.f ▷ (R).obj Z =
        (R).obj Z ◁ f.f ≫ (Y.2.β Z).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← f.comm, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact congrArg (fun t => t.unmop.hom.app m) a

/-- Read a relative central structure on a left module functor as right linearity. -/
def fromRelativeCenter : RelativeCenter R ⥤ Bᴹᵒᵖ where
  obj X := mop (ofRelativeCenter C D M X)
  map f := (ofRelativeCenterMap C D M f).mop

instance : (fromRelativeCenter C D M).Faithful where
  map_injective h := RelativeCenter.Hom.ext <| Quiver.Hom.unmop_inj <|
    ModuleFunctor.Hom.ext (congrArg (fun a => a.unmop.hom) h)

instance : (fromRelativeCenter C D M).Full where
  map_surjective {X Y} a := by
    refine ⟨⟨a.unmop.asLeft.mop, fun Z => ?_⟩, rfl⟩
    apply Quiver.Hom.unmop_inj
    apply ModuleFunctor.Hom.ext
    ext m
    let S := ((fromRelativeCenter C D M).obj X).unmop
    let T := ((fromRelativeCenter C D M).obj Y).unmop
    change a.unmop.hom.app _ ≫ δₗ T.toFunctor Z m =
      δₗ S.toFunctor Z m ≫ Z ⊴ₗ a.unmop.hom.app m
    apply (cancel_epi (μₗ S.toFunctor Z m)).mp
    rw [μₗ_comp_δₗ_assoc, ← Category.assoc, a.unmop.right, Category.assoc,
      μₗ_comp_δₗ, Category.comp_id]

/-- The right lineator of a bimodule functor, as an isomorphism of left module functors. -/
def relativeCrossingIso (T : B) (Y : Dᴹᵒᵖ) :
    mop T.toModuleFunctor ⊗ (R).obj Y ≅ (R).obj Y ⊗ mop T.toModuleFunctor := by
  let S := (mop T.toModuleFunctor ⊗ (R).obj Y).unmop
  let U := ((R).obj Y ⊗ mop T.toModuleFunctor).unmop
  let i : S.toFunctor ≅ U.toFunctor :=
    ((ModuleFunctor.actionCrossing Dᴹᵒᵖ M T.asRight).β Y).unmop
  have w : IsModuleNatTrans C i.inv := by
    intro X m
    change (μₗ (MonoidalRightAction.actionRight M Y.unmop) X (T.toFunctor.obj m) ≫
        μₗ T.toFunctor X m ⊵ᵣ Y.unmop) ≫ μₗ T.toFunctor Y (X ⊙ₗ m) = _
    rw [Category.assoc]
    exact T.interchange X m Y.unmop
  exact (ModuleFunctor.isoMk i (w.inv i.symm) w).mop

/-- The relative hexagon is right module associativity, tested on each object. -/
def relativeCrossing (T : B) : RelativeHalfBraiding R (mop T.toModuleFunctor) where
  β := relativeCrossingIso C D M T
  naturality f := by
    apply Quiver.Hom.unmop_inj
    apply ModuleFunctor.Hom.ext
    ext m
    exact δₗ_naturality_left T.toFunctor f m
  monoidal Y Z := by
    apply Quiver.Hom.unmop_inj
    apply ModuleFunctor.Hom.ext
    ext m
    exact congrArg (fun t => t.unmop.app m)
      ((ModuleFunctor.actionCrossing Dᴹᵒᵖ M T.asRight).monoidal Y Z)

instance : (fromRelativeCenter C D M).IsEquivalence where
  essSurj := ⟨fun T => ⟨⟨mop T.unmop.toModuleFunctor, relativeCrossing C D M T.unmop⟩,
    ⟨Iso.refl T⟩⟩⟩

end CatLib.BimoduleFunctor

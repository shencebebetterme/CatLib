/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:11:56 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RightTranslations
public import CatLib.TensorCategory.Module.ActionRelativeCenter
public import CatLib.TensorCategory.Module.AutomaticAdditivity

/-!
# Bimodule endofunctors as a relative Drinfeld center

A bimodule endofunctor `T` is a left module endofunctor with natural
crossings `T(m · Y) ≅ T(m) · Y`. The bimodule interchange says that
each crossing is a left module map. The relative hexagon for the right
translation functor `R : Dᴹᵒᵖ ⥤ C*_M` is the right lineator associativity.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  endofunctorMonoidalCategory linearModule

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
local notation "P" => M.carrier
local notation "R" => M.rightActionDual
local notation "A" => DualModuleCategory C P k
local notation "B" => BimoduleFunctor C D P P

/-- All bimodule endofunctors in this setting are right exact, since the action
is additive in the tensor variable and every object of `M` is projective. -/
theorem endofunctor_rightExact (T : B) : rightExactLinear k P P T.toFunctor := by
  let := Abelian.hasFiniteBiproducts (C := C)
  let (m : P) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := T.toModuleFunctor.additiveOfAction
  let (m : P) : Projective m := projective_of_semisimple M.semisimple _
  exact ⟨(exact_of_all_projective T.toFunctor).2, M.functor_linear M T⟩

/-- The object of `C*_M` underlying a bimodule endofunctor. -/
def underlyingDual (T : B) : A := mop ⟨T.toModuleFunctor, M.endofunctor_rightExact T⟩

/-- The inverse of the right lineator is the relative crossing
`T ⊗ R(Y) ≅ R(Y) ⊗ T`. -/
def relativeCrossingIso (T : B) (Y : Dᴹᵒᵖ) :
    M.underlyingDual T ⊗ (R).obj Y ≅ (R).obj Y ⊗ M.underlyingDual T := by
  let S := (M.underlyingDual T ⊗ (R).obj Y).unmop.obj
  let U := ((R).obj Y ⊗ M.underlyingDual T).unmop.obj
  let i : S.toFunctor ≅ U.toFunctor :=
    ((ModuleFunctor.actionCrossing Dᴹᵒᵖ P T.asRight).β Y).unmop
  have w : IsModuleNatTrans C i.inv := by
    intro X m
    change (μₗ (MonoidalRightAction.actionRight P Y.unmop) X (T.toFunctor.obj m) ≫
        μₗ T.toFunctor X m ⊵ᵣ Y.unmop) ≫ μₗ T.toFunctor Y (X ⊙ₗ m) = _
    rw [Category.assoc]
    exact T.interchange X m Y.unmop
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk i (w.inv i.symm) w)).mop

/-- Right linearity is exactly a relative half-braiding with the right
translation functor. -/
def relativeCrossing (T : B) : RelativeHalfBraiding R (M.underlyingDual T) where
  β := M.relativeCrossingIso T
  naturality f := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact δₗ_naturality_left T.toFunctor f m
  monoidal Y Z := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact congrArg (fun t => t.unmop.app m)
      ((ModuleFunctor.actionCrossing Dᴹᵒᵖ P T.asRight).monoidal Y Z)

/-- Send an actual bimodule endofunctor to the relative center of `R`.
On morphisms the underlying natural transformation is unchanged. -/
def toRelativeCenter : B ⥤ RelativeCenter R where
  obj T := ⟨M.underlyingDual T, M.relativeCrossing T⟩
  map {S T} a := ⟨(ObjectProperty.homMk a.asLeft).mop, fun Y => by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change a.hom.app _ ≫ δₗ T.toFunctor Y m =
      δₗ S.toFunctor Y m ≫ Y ⊴ₗ a.hom.app m
    apply (cancel_epi (μₗ S.toFunctor Y m)).mp
    rw [μₗ_comp_δₗ_assoc, ← Category.assoc, a.right, Category.assoc, μₗ_comp_δₗ, Category.comp_id]⟩

instance : M.toRelativeCenter.Faithful where
  map_injective w := BimoduleFunctor.Hom.ext (congrArg (fun a => a.f.unmop.hom.hom) w)

instance : M.toRelativeCenter.Full where
  map_surjective {S T} a := by
    let t := a.f.unmop.hom
    refine ⟨⟨t.hom, t.comm, ?_⟩, rfl⟩
    intro Y m
    have h := congrArg (fun b => b.unmop.hom.hom.app m) (a.comm Y)
    change t.hom.app _ ≫ δₗ T.toFunctor Y m =
      δₗ S.toFunctor Y m ≫ Y ⊴ₗ t.hom.app m at h
    apply (cancel_mono (δₗ T.toFunctor Y m)).mp
    rw [Category.assoc, h, μₗ_comp_δₗ_assoc, Category.assoc, μₗ_comp_δₗ, Category.comp_id]

/-- Forgetting left module structure, a relative crossing becomes a
crossing with the right action on the underlying category. -/
def rightActionCrossing (Z : RelativeCenter R) :
    RelativeHalfBraiding (curriedActionMop Dᴹᵒᵖ P) (mop Z.1.unmop.obj.toFunctor) where
  β Y := (ModuleFunctor.forget.mapIso ((ObjectProperty.ι _).mapIso (Z.2.β Y).unmop)).mop
  naturality f := by
    apply Quiver.Hom.unmop_inj
    ext m
    exact congrArg (fun t => t.unmop.hom.hom.app m) (Z.2.naturality f)
  monoidal Y W := by
    apply Quiver.Hom.unmop_inj
    ext m
    exact congrArg (fun t => t.unmop.hom.hom.app m) (Z.2.monoidal Y W)

/-- Recover the original right module structure from a relative crossing.
Left linearity of the inverse crossing gives precisely the interchange. -/
def ofRelativeCenter (Z : RelativeCenter R) : B where
  toModuleFunctor := Z.1.unmop.obj
  rightLinear := (M.rightActionCrossing Z).moduleFunctor.linear
  interchange X m Y := by
    have h := (Z.2.β (mop Y)).inv.unmop.hom.comm X m
    change (_ ≫ _) ≫ _ = _ at h
    rw [Category.assoc] at h
    exact h

/-- Forgetting and recovering the right lineator preserves every crossing. -/
def relativeCenterIso (Z : RelativeCenter R) :
    M.toRelativeCenter.obj (M.ofRelativeCenter Z) ≅ Z := by
  refine RelativeCenter.isoMk (Iso.refl _) fun Y => ?_
  simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  rfl

/-- Bimodule endofunctors of `M` are the relative center of its right
translation functor, with no invertibility assumption on `M`. -/
instance : M.toRelativeCenter.IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := ⟨fun Z => ⟨M.ofRelativeCenter Z, ⟨M.relativeCenterIso Z⟩⟩⟩

end CatLib.FiniteSemisimpleBimoduleCategory

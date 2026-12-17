/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:31:38 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.TwistedAverage
public import CatLib.FusionCategory.Finiteness.ModuleRestriction
public import CatLib.TensorCategory.Module.ExactCenterBimodule
public import CatLib.TensorCategory.Module.RestrictedBimodule
public import CatLib.TwoCategory.Modules.Relative.FlipFunctor
public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint

/-! # Twisted half-braidings on the double dual

A bimodule functor to a left twist still commutes with the right action.
Its left lineator intertwines the two translation functors on the double
dual. The equivariance condition on maps is precisely the second lineator
square.
-/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleModuleModel.Twisted
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction DualModuleCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction BimoduleFlip
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (F : C ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (M : SemisimpleModuleModel.{0} ℂ C)
local notation "R" => RightExactModuleFunctor C M.carrier M.carrier ℂ
local notation "D" => DualModuleCategory C M.carrier ℂ
local notation "N" => SemisimpleModuleModel.carrier (M.restrict F)
local notation "K" => DualModuleCategory D M.carrier ℂ
local notation "J" => doubleDualAction ℂ C M.carrier
local notation "B" => BimoduleFunctor C R M.carrier N

@[instance_reducible] def right : MonoidalRightAction R N :=
  evaluationRight ℂ C M.carrier
attribute [local instance] right

@[instance_reducible] def bimodule : BimoduleCategory C R N :=
  RestrictAction.bimodule F R M.carrier
attribute [local instance] bimodule

variable {F M}

section
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

structure RightFunctor (F : C ⥤ C) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
    (M : SemisimpleModuleModel.{0} ℂ C) where
  toFunctor : M.carrier ⥤ (M.restrict F).carrier
  linear : @Functor.LeftLinear _ _ _ _ toFunctor
    (RightExactModuleFunctor C M.carrier M.carrier ℂ)ᴹᵒᵖ _ _
    (monoidalOppositeLeftAction (RightExactModuleFunctor C M.carrier M.carrier ℂ) M.carrier)
    (monoidalOppositeLeftAction (RightExactModuleFunctor C M.carrier M.carrier ℂ) (M.restrict F).carrier)

end

/-- The two presentations of the evaluation action have the same lineators.
The right action has extra identity factors in its structural maps. -/
def fromRight (T : RightFunctor F M) : ModuleFunctor D M.carrier M.carrier where
  toFunctor := T.toFunctor
  linear := {
    μₗ X m := T.linear.μₗ X m
    δₗ X m := T.linear.δₗ X m
    μₗ_naturality_left f m := T.linear.μₗ_naturality_left f m
    μₗ_naturality_right X {_ _} f := T.linear.μₗ_naturality_right X f
    μₗ_associativity X Y m := by
      have h := T.linear.μₗ_associativity X Y m
      change _ ≫ T.toFunctor.map (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ _ at h
      change _ ≫ T.toFunctor.map (𝟙 _) = 𝟙 _ ≫ _
      rw [Category.id_comp]
      simp only [Category.id_comp] at h
      exact h
    μₗ_unitality m := by
      have h := T.linear.μₗ_unitality m
      change (𝟙 _ ≫ 𝟙 _) = _ ≫ T.toFunctor.map (𝟙 _ ≫ 𝟙 _) at h
      simp only [Category.id_comp] at h
      exact h
    δₗ_naturality_left f m := T.linear.δₗ_naturality_left f m
    δₗ_naturality_right X {_ _} f := T.linear.δₗ_naturality_right X f
    δₗ_associativity X Y m := by
      have h := T.linear.δₗ_associativity X Y m
      change _ ≫ (𝟙 _ ≫ 𝟙 _) = T.toFunctor.map (𝟙 _ ≫ 𝟙 _) ≫ _ at h
      simp only [Category.id_comp] at h
      exact h
    δₗ_unitality_inv m := by
      have h := T.linear.δₗ_unitality_inv m
      change (𝟙 _ ≫ 𝟙 _) = T.toFunctor.map (𝟙 _ ≫ 𝟙 _) ≫ _ at h
      simp only [Category.id_comp] at h
      exact h
    μₗ_comp_δₗ X m := T.linear.μₗ_comp_δₗ X m
    δₗ_comp_μₗ X m := T.linear.δₗ_comp_μₗ X m }

abbrev asEvaluation (T : B) := fromRight (F := F) (M := M) ⟨T.toFunctor,T.rightLinear⟩

def obj (T : B) : K := by
  let (m : M.carrier) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let (m : N) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := ModuleFunctor.additiveOfAction T.toModuleFunctor
  exact mop ⟨asEvaluation T, (Semisimple.exact_of_semisimple M.semisimple T.toFunctor).2,
    ModuleFunctor.linearOfAction ℂ T.toModuleFunctor⟩

def map {T U : B} (f : T ⟶ U) : obj T ⟶ obj U :=
  (ObjectProperty.homMk (show asEvaluation T ⟶ asEvaluation U from ⟨f.hom, fun Y m => f.right Y m⟩)).mop

def crossingIso (T : B) (X : C) :
    obj T ⊗ (J).obj X ≅ (J).obj (F.obj X) ⊗ obj T := by
  let S := (obj T ⊗ (J).obj X).unmop.obj
  let U := ((J).obj (F.obj X) ⊗ obj T).unmop.obj
  let i : S.toFunctor ≅ U.toFunctor := NatIso.ofComponents
    (fun m => (μₗIso T.toFunctor X m).symm)
    (fun f => δₗ_naturality_right T.toFunctor X f)
  have w : IsModuleNatTrans D i.inv := by
    intro Y m
    change (δₗ Y.unmop.obj.toFunctor (F.obj X) (T.toFunctor.obj m) ≫
        F.obj X ⊴ₗ T.rightLinear.μₗ Y m) ≫ T.linear.μₗ X (Y.unmop.obj.toFunctor.obj m) =
      Y.unmop.obj.toFunctor.map (T.linear.μₗ X m) ≫ T.rightLinear.μₗ Y (X ⊙ₗ m) ≫
        T.toFunctor.map (δₗ Y.unmop.obj.toFunctor X m)
    apply (cancel_epi (μₗ Y.unmop.obj.toFunctor (F.obj X) (T.toFunctor.obj m))).mp
    rw [Category.assoc, μₗ_comp_δₗ_assoc]
    erw [reassoc_of% (T.interchange X m Y.unmop), ← T.toFunctor.map_comp,
      μₗ_comp_δₗ, T.toFunctor.map_id, Category.comp_id]
    rfl
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk i (w.inv i.symm) w)).mop

def crossing (T : B) : TwistedHalfBraiding J (F ⋙ J) (obj T) where
  β := crossingIso T
  naturality f := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact δₗ_naturality_left T.toFunctor f m
  tensor X Y := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ T.toFunctor.map (αₗ X Y m).inv ≫ δₗ T.toFunctor _ m =
      δₗ T.toFunctor X _ ≫ 𝟙 _ ≫ X ⊴ₗ δₗ T.toFunctor Y m ≫ 𝟙 _ ≫ (αₗ X Y (T.toFunctor.obj m)).inv
    simpa only [Category.id_comp] using (δₗ_associativity_inv T.toFunctor X Y m).symm

theorem comm {T U : B} (f : T ⟶ U) : (crossing T).Comm (crossing U) (map f) := by
  intro X
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change f.hom.app _ ≫ δₗ U.toFunctor X m = δₗ T.toFunctor X m ≫ X ⊴ₗ f.hom.app m
  apply (cancel_epi (μₗ T.toFunctor X m)).mp
  rw [μₗ_comp_δₗ_assoc, ← Category.assoc, f.left, Category.assoc, μₗ_comp_δₗ, Category.comp_id]

def lift {T U : B} (f : obj T ⟶ obj U) (h : (crossing T).Comm (crossing U) f) : T ⟶ U where
  hom := f.unmop.hom.hom
  right Y m := f.unmop.hom.comm Y m
  left X m := by
    have e := congrArg (fun t => t.unmop.hom.hom.app m) (h X)
    change f.unmop.hom.hom.app _ ≫ δₗ U.toFunctor X m =
      δₗ T.toFunctor X m ≫ X ⊴ₗ f.unmop.hom.hom.app m at e
    apply (cancel_mono (δₗ U.toFunctor X m)).mp
    rw [Category.assoc, e, μₗ_comp_δₗ_assoc, Category.assoc, μₗ_comp_δₗ, Category.comp_id]

end CatLib.SemisimpleModuleModel.Twisted

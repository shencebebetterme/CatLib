/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:07:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionUniqueness
public import CatLib.TensorCategory.Module.MoritaTransport
public import CatLib.TensorCategory.Module.MoritaRestriction

/-! # Coherent actions on a generating module functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe v
variable {k : Type*} [Field k] {A B M H : Type*}
    [Category.{v} A] [Category* B] [Category.{v} M] [Category* H]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian H] [Linear k H]
    [MonoidalLeftAction A M] [MonoidalLeftAction B H]
    (i : A ⥤ B) [i.Monoidal]
variable (F : (DualModuleCategory A M k) ⥤ DualModuleCategory B H k) [F.Monoidal]
    (J : letI := RestrictAction.action i H; ModuleFunctor A M H)

/-- An action of the dual on H whose restriction to J is the tautological
action on M, with the comparison made in A-module functors. -/
structure SliceAction where
  iso : letI := RestrictAction.action i H
        ∀ X : (DualModuleCategory A M k), J.comp ((RestrictAction.restrict i) (F.obj X).unmop.obj) ≅ X.unmop.obj.comp J
  natural : letI := RestrictAction.action i H
    ∀ {X Y : (DualModuleCategory A M k)} (g : X ⟶ Y) m,
    (F.map g).unmop.hom.hom.app (J.toFunctor.obj m) ≫ (iso Y).hom.hom.app m =
      (iso X).hom.hom.app m ≫ J.toFunctor.map (g.unmop.hom.hom.app m)
  unit : letI := RestrictAction.action i H
    ∀ m, (ε F).unmop.hom.hom.app (J.toFunctor.obj m) ≫ (iso (𝟙_ (DualModuleCategory A M k))).hom.hom.app m = 𝟙 _
  tensor : letI := RestrictAction.action i H
    ∀ X Y m, (μ F X Y).unmop.hom.hom.app (J.toFunctor.obj m) ≫ (iso (X ⊗ Y)).hom.hom.app m =
      (F.obj X).unmop.obj.toFunctor.map ((iso Y).hom.hom.app m) ≫
        (iso X).hom.hom.app (Y.unmop.obj.toFunctor.obj m)

local notation "D" => DualModuleCategory A M k
local notation "R" => RestrictAction.restrict i
local notation "U" => (letI := RestrictAction.action i H; J.toFunctor)

namespace SliceAction
attribute [reassoc] natural
variable {i F J} (s : SliceAction i F J)
    {K : letI := RestrictAction.action i H; ModuleFunctor A M H}
    (p : letI := RestrictAction.action i H; K ≅ J)
local notation "V" => (letI := RestrictAction.action i H; K.toFunctor)
local notation "G" => fun X => (F.obj X).unmop.obj.toFunctor

/-- Change the marked slice by a module isomorphism. -/
def changeSlice : SliceAction i F K := by
  let := RestrictAction.action i H
  refine {
    iso := fun X => (ModuleFunctor.postcompose ((R) (F.obj X).unmop.obj) M).mapIso p ≪≫
      s.iso X ≪≫ (ModuleFunctor.precompose X.unmop.obj H).mapIso p.symm
    natural := ?_
    unit := ?_
    tensor := ?_ }
  · intro X Y f m
    change (F.map f).unmop.hom.hom.app ((V).obj m) ≫
      (((G) Y).map (p.hom.hom.app m) ≫ (s.iso Y).hom.hom.app m ≫ p.inv.hom.app _) =
      (((G) X).map (p.hom.hom.app m) ≫ (s.iso X).hom.hom.app m ≫ p.inv.hom.app _) ≫ _
    rw [← (F.map f).unmop.hom.hom.naturality_assoc, s.natural_assoc,
      Category.assoc,Category.assoc,p.inv.hom.naturality]
  · intro m
    change (ε F).unmop.hom.hom.app ((V).obj m) ≫
      (((G) (𝟙_ (D))).map (p.hom.hom.app m) ≫ (s.iso _).hom.hom.app m ≫ p.inv.hom.app m) = _
    rw [← (ε F).unmop.hom.hom.naturality_assoc,← Category.assoc ((ε F).unmop.hom.hom.app _),
      s.unit, Category.id_comp]
    exact (ModuleFunctor.forget.mapIso p).hom_inv_id_app m
  · intro X Y m
    let n := Y.unmop.obj.toFunctor.obj m
    change (μ F X Y).unmop.hom.hom.app ((V).obj m) ≫
      (((G) (X ⊗ Y)).map (p.hom.hom.app m) ≫ (s.iso _).hom.hom.app m ≫ p.inv.hom.app _) =
      ((G) X).map (((G) Y).map (p.hom.hom.app m) ≫ (s.iso Y).hom.hom.app m ≫ p.inv.hom.app n) ≫
      ((G) X).map (p.hom.hom.app n) ≫ (s.iso X).hom.hom.app n ≫ p.inv.hom.app _
    have he : p.inv.hom.app n ≫ p.hom.hom.app n = 𝟙 _ :=
      (ModuleFunctor.forget.mapIso p).inv_hom_id_app n
    rw [← (μ F X Y).unmop.hom.hom.naturality_assoc,← Category.assoc ((μ F X Y).unmop.hom.hom.app _),
      s.tensor]
    simp only [CategoryTheory.Functor.map_comp,Category.assoc]
    erw [← Category.assoc (((G) X).map (p.inv.hom.app n)),← CategoryTheory.Functor.map_comp,
      he,CategoryTheory.Functor.map_id,Category.id_comp]
    rfl

end SliceAction
end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:56:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.InductionAction
public import CatLib.TensorCategory.Module.ExactInduction

/-! # Induced module categories in the image algebra model -/

@[expose] public section
noncomputable section
namespace CatLib.InducedModule
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4096
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction LeftActionModules.rightAction
universe v u
open RightModules FiniteTensorCategory
attribute [local instance] FiniteMultitensorCategory.reverseTensor
variable {k : Type*} [Field k] {C B : Type*} [Category.{v} C] [Category.{v} B]
    [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    (F : C ⥤ B) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (R : Mon C)
set_option quotPrecheck false
local notation "W" => RightModules (F.mapMon.obj R).X
local notation "L" => LeftActionModules Cᴹᵒᵖ (mop R.X)
local notation "J" => laxImage F R

/-- The inclusion on modules over an algebra. -/
def imageSlice :
    letI := RestrictAction.action F (W)
    RightExactModuleFunctor C (RightModules R.X) (W) k := by
  letI := RestrictAction.action F (W)
  let U := (rightModuleMonad (F.mapMon.obj R).X).forget
  let := TensorFunctor.colimits (F := F) k
  let : PreservesFiniteColimits ((J) ⋙ U) :=
    inferInstanceAs (PreservesFiniteColimits ((rightModuleMonad R.X).forget ⋙ F))
  exact ⟨{ toFunctor := (J), linear := imageLinear F R },
    preservesFiniteColimits_of_reflects_of_preserves (J) U,
    ⟨fun {X Y} f r => Monad.Algebra.Hom.ext (F.map_smul r f.f)⟩⟩

/-- First move the right action to a left action of the reversed algebra. -/
def reverseProduct :
    letI := RestrictAction.right F B
    RelativeDeligneTensorProduct.{v,u} (C := Cᴹᵒᵖ) (M := RightModules R.X) (N := B)
      (P := W) k := by
  letI := RestrictAction.right F B
  let := TensorFunctor.colimits (F := F) k
  let (X : Cᴹᵒᵖ) : (actionLeft B X).Additive :=
    inferInstanceAs (tensorRight (F.obj X.unmop)).Additive
  let (X : Cᴹᵒᵖ) : (actionLeft B X).Linear k :=
    inferInstanceAs ((tensorRight (F.obj X.unmop)).Linear k)
  let (X : Cᴹᵒᵖ) : PreservesFiniteColimits (actionLeft B X) :=
    inferInstanceAs (PreservesFiniteColimits (tensorRight (F.obj X.unmop)))
  let (b : B) : (actionRight Cᴹᵒᵖ b).Linear k :=
    inferInstanceAs ((unmopFunctor C ⋙ F ⋙ tensorLeft b).Linear k)
  let : (unmopFunctor C).IsEquivalence := (unmopEquiv C).isEquivalence_functor
  let (b : B) : PreservesFiniteColimits (actionRight Cᴹᵒᵖ b) :=
    inferInstanceAs (PreservesFiniteColimits (unmopFunctor C ⋙ F ⋙ tensorLeft b))
  let P := LeftActionModules.relativeDeligne (N := B) (A := mop R.X) k
  let : (reverseModule R).toFunctor.Linear k :=
    ⟨fun {X Y} f r => Monad.Algebra.Hom.ext rfl⟩
  let : (imageEquivalence R F).functor.Linear k :=
    ⟨fun {X Y} f r => Monad.Algebra.Hom.ext rfl⟩
  exact (P.ofRightEquivalence (reverseModule R)).ofTargetEquivalence (imageEquivalence R F).functor

attribute [local instance] Bimodule.linearModuleCategory
local notation "I" => imageSlice (k := k) F R
local notation "U" => paired F (I)
open Functor.LaxMonoidal

def pairComparison :
    letI := RestrictAction.right F B
    (reverseProduct.{v,u} (k := k) F R).tensor.obj.toFunctor ≅ (U).obj.flip.toFunctor := by
  letI := RestrictAction.right F B
  refine NatIso.ofComponents (fun z => Monad.Algebra.isoMk
    (Iso.refl (z.2 ⊗ F.obj z.1.A)) ?_) ?_
  · change (𝟙 _ ▷ F.obj R.X) ≫ ((α_ _ _ _).hom ≫ _ ◁ (μ F _ _ ≫ F.map z.1.a)) =
      (((α_ _ _ _).hom ≫ _ ◁ μ F _ _) ≫ _ ◁ F.map z.1.a) ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp]
  · rintro ⟨m,b⟩ ⟨n,c⟩ ⟨f,g⟩
    apply Monad.Algebra.Hom.ext
    change (b ◁ F.map f.f ≫ g ▷ F.obj n.A) ≫ 𝟙 _ = 𝟙 _ ≫ (g ⊗ₘ F.map f.f)
    simp [MonoidalCategory.tensorHom_def,whisker_exchange]

/-- The universal pairing is the action on the image of each module. -/
def imageProduct :
    letI := RestrictAction.right F B
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := B) (N := RightModules R.X)
      (P := W) k := by
  letI := RestrictAction.right F B
  refine ofFlip (reverseProduct.{v,u} (k := k) F R) (U) (BalancedBifunctor.isoMk (pairComparison.{v,u} F R) ?_)
  intro m x b
  change _ ≫ _ = _ ≫ ((U).obj.balance b x.unmop m).inv
  rw [Iso.eq_comp_inv, Category.assoc, balance]
  apply Monad.Algebra.Hom.ext
  change ((_ ≫ (b ◁ Functor.OplaxMonoidal.δ F x.unmop m.A ≫
    (α_ b (F.obj x.unmop) (F.obj m.A)).inv)) ≫ 𝟙 _ ≫
    ((α_ b _ _).hom ≫ (𝟙 b ⊗ₘ μ F x.unmop m.A))) = 𝟙 _
  simp
  let t := μₗIso (reverseModule R).toFunctor (mop x) m
  have h : t.inv.f = 𝟙 (mop (x.unmop ⊗ m.A)) := by
    have q := congrArg Monad.Algebra.Hom.f t.hom_inv_id
    change 𝟙 _ ≫ t.inv.f = 𝟙 _ at q
    exact (Category.id_comp _).symm.trans q
  change (b ◁ F.map t.inv.f.unmop ≫ 𝟙 b ▷ _) = 𝟙 _
  rw [h]
  change b ◁ F.map (𝟙 _) ≫ 𝟙 b ▷ _ = 𝟙 _
  simp

end CatLib.InducedModule

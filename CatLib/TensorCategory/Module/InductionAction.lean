/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:54:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedPair
public import CatLib.TensorCategory.Module.ModuleImageLinear
public import CatLib.TensorCategory.Module.RelativeDeligneFlip
public import CatLib.TensorCategory.Module.RelativeDeligneTransport
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
public import CatLib.TensorCategory.Module.RelativeDeligneTarget

/-! # Right modules as left actions for a reversed tensor product -/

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
variable {C B : Type*} [Category* C] [Category* B] [MonoidalCategory C] [MonoidalCategory B]

section
variable (R : Mon C)
local notation "L" => LeftActionModules Cᴹᵒᵖ (mop R.X)
local notation "M" => RightModules R.X
local notation "D" => (Cᴹᵒᵖ)ᴹᵒᵖ

def reverse : M ≌ L where
  functor := {
    obj m := {
      A := mop m.A
      a := m.a.mop
      unit := Quiver.Hom.unmop_inj m.unit
      assoc := Quiver.Hom.unmop_inj m.assoc }
    map f := { f := f.f.mop, h := Quiver.Hom.unmop_inj f.h } }
  inverse := {
    obj m := {
      A := m.A.unmop
      a := m.a.unmop
      unit := congrArg Quiver.Hom.unmop m.unit
      assoc := congrArg Quiver.Hom.unmop m.assoc }
    map f := { f := f.f.unmop, h := congrArg Quiver.Hom.unmop f.h } }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

def reverseModule : ModuleEquivalence D M L := by
  let F := (reverse R).functor
  let t (X : D) (m : M) : X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m) :=
    Monad.Algebra.isoMk (by exact Iso.refl _) (by
      change (mop R.X ◁ 𝟙 _) ≫ _ = _ ≫ 𝟙 _
      simp
      rfl)
  letI : F.LaxLeftLinear D := {
    μₗ X m := (t X m).hom
    μₗ_naturality_left := by
      intro X Y f m
      apply Monad.Algebra.Hom.ext
      apply Quiver.Hom.unmop_inj
      change (f.unmop.unmop ▷ m.A) ≫ 𝟙 _ = 𝟙 _ ≫ (f.unmop.unmop ⊗ₘ 𝟙 m.A)
      simp
    μₗ_naturality_right := by
      intro X m n f
      apply Monad.Algebra.Hom.ext
      apply Quiver.Hom.unmop_inj
      change (X.unmop.unmop ◁ f.f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X.unmop.unmop ⊗ₘ f.f)
      simp
    μₗ_associativity := by
      intro X Y m
      apply Monad.Algebra.Hom.ext
      change 𝟙 _ ≫ _ = (αᵣ (F.obj m) Y.unmop X.unmop).hom.f ≫ (𝟙 _ ▷ _) ≫ 𝟙 _
      rw [LeftActionModules.rightAssoc_carrier]
      simp
      exact (Category.comp_id _).symm
    μₗ_unitality := by
      intro m
      apply Monad.Algebra.Hom.ext
      change (_ ≫ 𝟙 _) = 𝟙 _ ≫ _
      simp
      rfl }
  letI (X : D) (m : M) : IsIso (μₗ F X m) := (t X m).isIso_hom
  exact { toFunctor := F
          linear := ModuleInternalHom.leftLinearOfIsIso F
          isEquivalence := (reverse R).isEquivalence_functor }

variable (F : C ⥤ B) [F.Monoidal]
local notation "S" => F.mapMon.obj R
open Functor.LaxMonoidal MonObj
theorem unit_eq (b : B) :
    let := RestrictAction.right F B
    (leftActionMonad B (mop R.X)).η.app b = (rightModuleMonad (S).X).η.app b := by
  let := RestrictAction.right F B
  change ((ρ_ b).inv ≫ b ◁ ε F) ≫ b ◁ F.map η[R.X] =
    (ρ_ b).inv ≫ b ◁ (ε F ≫ F.map η[R.X])
  rw [Category.assoc,whiskerLeft_comp]

theorem mul_eq (b : B) :
    let := RestrictAction.right F B
    (leftActionMonad B (mop R.X)).μ.app b = (rightModuleMonad (S).X).μ.app b := by
  let := RestrictAction.right F B
  change ((α_ b (F.obj R.X) (F.obj R.X)).hom ≫ b ◁ Functor.LaxMonoidal.μ F R.X R.X) ≫
    b ◁ F.map μ[R.X] = (α_ b (F.obj R.X) (F.obj R.X)).hom ≫
      b ◁ (Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X])
  rw [Category.assoc,whiskerLeft_comp]

/-- A left action of the reversed algebra in the restricted module
category is a right action of its image in the larger tensor category. -/
def imageEquivalence :
    letI := RestrictAction.right F B
    LeftActionModules B (mop R.X) ≌ RightModules (S).X := by
  letI := RestrictAction.right F B
  refine {
    functor := {
      obj m := {
        A := m.A
        a := m.a
        unit := by rw [← unit_eq]; exact m.unit
        assoc := by rw [← mul_eq]; exact m.assoc }
      map f := { f := f.f, h := f.h } }
    inverse := {
      obj m := {
        A := m.A
        a := m.a
        unit := by rw [unit_eq]; exact m.unit
        assoc := by rw [mul_eq]; exact m.assoc }
      map f := { f := f.f, h := f.h } }
    unitIso := Iso.refl _
    counitIso := Iso.refl _ }

end
section
variable {N W : Type*} [Category* N] [Category* W] [Abelian N] [Abelian W]
    {k : Type*} [Field k] [Abelian B] [Linear k B] [Linear k N] [Linear k W]
    [MonoidalRightAction C B] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := Cᴹᵒᵖ) (M := N) (N := B) (P := W) k)
    (p : RightExactBalancedFunctor C B N W k)

/-- A product may be checked after exchanging its variables. -/
def ofFlip (e : T.tensor.obj ≅ p.obj.flip) :
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := B) (N := N) (P := W) k where
  tensor := p
  universal E _ _ _ := by
    let U := relativeDeligneRestriction E k p
    let V := flipBalanced (C := C) (M := B) (N := N) (P := E) (k := k)
    let := T.universal E
    have : (U ⋙ V).IsEquivalence := by
      apply Functor.isEquivalence_of_iso (F := relativeDeligneRestriction E k T.tensor)
      refine NatIso.ofComponents (fun G => ObjectProperty.isoMk _
        ((BalancedBifunctor.postcomposition G.obj).mapIso e)) ?_
      intro G H f
      apply ObjectProperty.hom_ext
      apply BalancedBifunctor.Hom.ext
      ext z
      exact (f.hom.naturality (e.hom.hom.app z)).symm
    exact Functor.isEquivalence_of_comp_right U V

end
end CatLib.InducedModule

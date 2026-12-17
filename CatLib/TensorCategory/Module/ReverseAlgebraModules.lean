/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:49:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneExterior
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # Right modules in the reverse tensor category

A right action of `A` in the reverse tensor category is a left action
`A ⊗ m → m` in the original category. This identification intertwines
tensoring on the free side.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalRightAction MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Cᴹᵒᵖ) [MonObj A]
local notation "L" => LeftActionModules C A.unmop
local notation "R" => RightModules A
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction

/-- Reinterpret `m ⋆ A → m` as `A ⊗ m → m`. -/
def unmop : R ⥤ L where
  obj m := {
    A := m.A.unmop
    a := m.a.unmop
    unit := congrArg Quiver.Hom.unmop m.unit
    assoc := congrArg Quiver.Hom.unmop m.assoc }
  map f := { f := f.f.unmop, h := congrArg Quiver.Hom.unmop f.h }

/-- Left and right actions are interchanged by reversing the tensor order. -/
def unmopEquivalence : R ≌ L where
  functor := unmop A
  inverse := {
    obj m := {
      A := mop m.A
      a := m.a.mop
      unit := Quiver.Hom.unmop_inj m.unit
      assoc := Quiver.Hom.unmop_inj m.assoc }
    map f := { f := f.f.mop, h := Quiver.Hom.unmop_inj f.h } }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Unreversing the tensor order gives a module equivalence
`(C^rev)_A ≃ {}_A C`; its lineator is the identity on `m ⊗ X`. -/
def unmopModuleEquivalence : ModuleEquivalence Cᴹᵒᵖ R L := by
  let F := unmop A
  let t (X : Cᴹᵒᵖ) (m : R) : X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m) :=
    Monad.Algebra.isoMk (by exact Iso.refl _) (by
      change A.unmop ◁ 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp
      rfl)
  letI : F.LaxLeftLinear Cᴹᵒᵖ := {
    μₗ X m := (t X m).hom
    μₗ_naturality_left := by
      intro X Y f m
      apply Monad.Algebra.Hom.ext
      change (_ ◁ f.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ⊗ₘ f.unmop)
      simp
    μₗ_naturality_right := by
      intro X m n f
      apply Monad.Algebra.Hom.ext
      change (f.f.unmop ▷ _) ≫ 𝟙 _ = 𝟙 _ ≫ (f.f.unmop ⊗ₘ 𝟙 _)
      simp
    μₗ_associativity := by
      intro X Y m
      apply Monad.Algebra.Hom.ext
      change 𝟙 _ ≫ (α_ _ _ _).inv = (αᵣ (F.obj m) Y.unmop X.unmop).hom.f ≫ (𝟙 _ ▷ _) ≫ 𝟙 _
      rw [LeftActionModules.rightAssoc_carrier]
      simp
      exact (Category.comp_id _).symm
    μₗ_unitality := by
      intro m
      apply Monad.Algebra.Hom.ext
      change (ρ_ _).hom ≫ 𝟙 _ = 𝟙 _ ≫ (ρ_ _).hom
      simp }
  letI (X : Cᴹᵒᵖ) (m : R) : IsIso (μₗ F X m) := (t X m).isIso_hom
  exact { toFunctor := F
          linear := ModuleInternalHom.leftLinearOfIsIso F
          isEquivalence := (unmopEquivalence A).isEquivalence_functor }

end CatLib.RightModules

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:29:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionModules
public import CatLib.TensorCategory.Module.RelativeDeligneExterior
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.Twisted
public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Exterior.BraidedAction
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # Change of presentation of module categories

The comparison between bundled algebra modules and action monad algebras
is compatible with right tensoring. For a braided base the inverse braiding
identifies the induced left action with the one on action monad algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalRightAction MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A]
attribute [local instance] rightAction MonoidalLeftAction.monoidalOppositeLeftAction

/-- The right action is tensoring on the right in either presentation. -/
def fromModRight : ModuleEquivalence Cᴹᵒᵖ (Mod C A) (LeftActionModules C A) := by
  let F := fromMod C A
  let t (X : Cᴹᵒᵖ) (m : Mod C A) : X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m) :=
    Monad.Algebra.isoMk (by exact Iso.refl _) (by
      change A ◁ 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp
      rfl)
  letI : F.LaxLeftLinear Cᴹᵒᵖ := {
    μₗ X m := (t X m).hom
    μₗ_naturality_left := by
      intro X Y f m
      apply Monad.Algebra.Hom.ext
      change (_ ◁ f.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ (_ ◁ f.unmop)
      simp
    μₗ_naturality_right := by
      intro X m n f
      apply Monad.Algebra.Hom.ext
      change (f.hom ▷ _) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ▷ _)
      simp
    μₗ_associativity := by
      intro X Y m
      apply Monad.Algebra.Hom.ext
      change 𝟙 _ ≫ (α_ _ _ _).inv = (αᵣ (F.obj m) Y.unmop X.unmop).hom.f ≫ (𝟙 _ ▷ _) ≫ 𝟙 _
      rw [rightAssoc_carrier]
      simp
      exact (Category.comp_id _).symm
    μₗ_unitality := by
      intro m
      apply Monad.Algebra.Hom.ext
      change (ρ_ _).hom ≫ 𝟙 _ = 𝟙 _ ≫ (ρ_ _).hom
      simp }
  letI (X : Cᴹᵒᵖ) (m : Mod C A) : IsIso (μₗ F X m) := (t X m).isIso_hom
  exact { toFunctor := F
          linear := ModuleInternalHom.leftLinearOfIsIso F
          isEquivalence := (modEquivalence C A).isEquivalence_functor }

variable [BraidedCategory C]
open BraidedCategory
attribute [local instance] Braided.action

/-- A right action becomes a left action by restriction along the braided
equivalence with the monoidal opposite. -/
@[instance_reducible] def leftFromRight (C M : Type*) [Category* C] [Category* M]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalRightAction C M] :
    MonoidalLeftAction C M :=
  RestrictAction.action (mopFunctor C) M

/-- The inverse braiding moves the added factor to the right of the module. -/
def fromModLeftIso (X : C) (m : Mod C A) :
    X ⊙ₗ (fromMod C A).obj m ≅ (fromMod C A).obj (m ⊙ᵣ X) :=
  Monad.Algebra.isoMk (β_ m.X X).symm (by
    let f := ModObj.smul (M := A) (X := m.X)
    change A ◁ (β_ m.X X).inv ≫ (α_ A m.X X).inv ≫ f ▷ X =
      ((((α_ A X m.X).inv ≫ (β_ A X).hom ▷ m.X) ≫ (α_ X A m.X).hom) ≫ X ◁ f) ≫ (β_ m.X X).inv
    simp only [Category.assoc, braiding_inv_naturality_right, braiding_tensor_left_inv,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc])

/-- The comparison identifies the left action induced by the right module
structure with the braided translations used in the exterior product. -/
def fromModLeft :
    letI := leftFromRight C (Mod C A)
    ModuleEquivalence C (Mod C A) (LeftActionModules C A) := by
  letI := leftFromRight C (Mod C A)
  let F := fromMod C A
  letI : F.LaxLeftLinear C := {
    μₗ X m := (fromModLeftIso A X m).hom
    μₗ_naturality_left := by
      intro X Y f m
      exact Monad.Algebra.Hom.ext (braiding_inv_naturality_left f m.X)
    μₗ_naturality_right := by
      intro X m n f
      exact Monad.Algebra.Hom.ext (braiding_inv_naturality_right X f.hom)
    μₗ_associativity := by
      intro X Y m
      apply Monad.Algebra.Hom.ext
      change (β_ m.X (X ⊗ Y)).inv ≫ m.X ◁ (β_ Y X).inv ≫ (α_ m.X Y X).inv =
        (α_ X Y m.X).hom ≫ X ◁ (β_ m.X Y).inv ≫ (β_ (m.X ⊗ Y) X).inv
      rw [braiding_tensor_right_inv, braiding_tensor_left_inv]
      simp only [Category.assoc]
    μₗ_unitality := by
      intro m
      apply Monad.Algebra.Hom.ext
      change (λ_ m.X).hom = (β_ m.X (𝟙_ C)).inv ≫ m.X ◁ 𝟙 _ ≫ (ρ_ m.X).hom
      simp }
  letI (X : C) (m : Mod C A) : IsIso (μₗ F X m) := (fromModLeftIso A X m).isIso_hom
  exact { toFunctor := F
          linear := ModuleInternalHom.leftLinearOfIsIso F
          isEquivalence := (modEquivalence C A).isEquivalence_functor }

end CatLib.LeftActionModules

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:09:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monad.Adjunction

/-! # The Kleisli category as the full image of a monoidal left adjoint -/

@[expose] public section
noncomputable section
namespace CatLib.KleisliComparison
open CategoryTheory Category Kleisli.Adjunction
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R)
local notation "T" => a.toMonad
local notation "L" => toKleisli (T)
local notation "U" => fromKleisli (T)

/-- The comparison takes a Kleisli arrow to its transpose under the original adjunction. -/
def comparison : Kleisli (T) ⥤ D where
  obj X := F.obj X.of
  map f := (a.homEquiv _ _).symm f.of
  map_id X := by
    change F.map (a.unit.app X.of) ≫ a.counit.app (F.obj X.of) = _
    exact a.left_triangle_components _
  map_comp {X Y Z} f g := by
    rw [← a.homEquiv_naturality_right_symm]
    apply congrArg (a.homEquiv _ _).symm
    change f.of ≫ R.map (F.map g.of) ≫ R.map (a.counit.app _) =
      f.of ≫ R.map (F.map g.of ≫ a.counit.app _)
    rw [R.map_comp]

local notation "K" => comparison a

instance : (K).Full where
  map_surjective f := ⟨⟨a.homEquiv _ _ f⟩, (a.homEquiv _ _).symm_apply_apply _⟩

instance : (K).Faithful where
  map_injective h := Kleisli.hom_ext ((a.homEquiv _ _).symm.injective h)

instance [F.EssSurj] : (K).EssSurj where
  mem_essImage Y := ⟨(L).obj (F.objPreimage Y), ⟨F.objObjPreimageIso Y⟩⟩

@[simp] theorem free_map {X Y : C} (f : X ⟶ Y) : (K).map ((L).map f) = F.map f := by
  change F.map (f ≫ a.unit.app Y) ≫ a.counit.app (F.obj Y) = _
  rw [F.map_comp, assoc, a.left_triangle_components, comp_id]

@[simp] theorem forget_map {X Y : Kleisli (T)} (f : X ⟶ Y) :
    R.map ((K).map f) = (U).map f := by
  change R.map (F.map f.of ≫ a.counit.app _) = _
  rw [R.map_comp]
  rfl

def freeIso : (L) ⋙ (K) ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp only [Functor.comp_map, free_map, Iso.refl_hom, comp_id, id_comp]

def forgetIso : (K) ⋙ R ≅ (U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp only [Functor.comp_map, forget_map, Iso.refl_hom, comp_id, id_comp]

open MonoidalCategory Functor.Monoidal
variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

def tensors : TensorRepresentatives (K) where
  tensor X Y := (L).obj (X.of ⊗ Y.of)
  unit := (L).obj (𝟙_ C)
  tensorIso X Y := μIso F X.of Y.of
  unitIso := εIso F

@[instance_reducible] def monoidal : MonoidalCategory (Kleisli (T)) := (tensors a).monoidal

@[instance_reducible] def strong : letI := monoidal a; (K).Monoidal :=
  (tensors a).functorMonoidal

instance [F.EssSurj] : (K).IsEquivalence where

/-- Essential surjectivity identifies the target with the Kleisli category. -/
def equivalence [F.EssSurj] : Kleisli (T) ≌ D := (K).asEquivalence

open Functor.LaxMonoidal
attribute [local instance] monoidal strong

/-- The free functor has identity constraints for these representatives. -/
@[instance_reducible] def freeStrong : (L).Monoidal := by
  letI := Functor.Monoidal.transport (freeIso a).symm
  letI := laxMonoidalOfComposite (L) (K) (𝟙 _) (fun X Y => 𝟙 _) (by
    rw [(K).map_id,comp_id]
    change ε F = ε F ≫ 𝟙 _
    rw [comp_id]) (by
      intro X Y
      rw [(K).map_id,comp_id]
      change μ F X Y = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F X Y ≫ 𝟙 _
      simp)
  have : IsIso (ε (L)) := by change IsIso (𝟙 _); infer_instance
  have : ∀ X Y, IsIso (μ (L) X Y) := fun _ _ => by change IsIso (𝟙 _); infer_instance
  exact Functor.Monoidal.ofLaxMonoidal (L)

end CatLib.KleisliComparison

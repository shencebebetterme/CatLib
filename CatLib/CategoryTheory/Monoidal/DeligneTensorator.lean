/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:06:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneMultilinear
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import CatLib.TensorCategory.DeligneTensorLift
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-! # Descent of a tensor comparison along the exterior product

Separate right exactness and linearity allow the tensorator on exterior
pairs to descend uniquely. The comparison formula also applies to objects
specified up to isomorphism with an exterior pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.ExteriorTensorator
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {X P A : Type*} [Category* X] [Category* P] [Category* A]
    [MonoidalCategory X] [MonoidalCategory P] [MonoidalCategory A]
    (U : X ⥤ P) [U.Monoidal] (F : P ⥤ A) (G : X ⥤ A) [G.Monoidal] (e : U ⋙ F ≅ G)

/-- The tensor comparison on the image of a monoidal functor. -/
def comparison :
    U ⋙ curriedTensorPre F ⋙ (whiskeringLeft _ _ _).obj U ≅
      U ⋙ curriedTensorPost F ⋙ (whiskeringLeft _ _ _).obj U := by
  let pre : U ⋙ curriedTensorPre F ⋙ (whiskeringLeft _ _ _).obj U ≅ curriedTensorPre G :=
    curriedTensorPreFunctor.mapIso e
  let post : U ⋙ curriedTensorPost F ⋙ (whiskeringLeft _ _ _).obj U ≅ curriedTensorPost G :=
    (postcompose₂.obj F).mapIso (curriedTensorPreIsoPost U) ≪≫ curriedTensorPostFunctor.mapIso e
  exact pre ≪≫ curriedTensorPreIsoPost G ≪≫ post.symm

@[simp] theorem comparison_hom_app (x y : X) :
    ((comparison U F G e).hom.app x).app y =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ U x y) := rfl

variable (j : curriedTensorPre F ≅ curriedTensorPost F)
    (hj : ∀ x y, (j.hom.app (U.obj x)).app (U.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ U x y))

include hj
set_option backward.defeqAttrib.useBackward true in
/-- The tensorator on any two objects presented by isomorphisms to exterior products. -/
theorem app_iso {x y : X} {p q : P}
    (i : p ≅ U.obj x) (l : q ≅ U.obj y) :
    ((j).hom.app p).app q =
      ((F.map i.hom ≫ e.hom.app x) ⊗ₘ (F.map l.hom ≫ e.hom.app y)) ≫
      μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ U x y ≫ (i.inv ⊗ₘ l.inv)) := by
  have h₁ := ((j).hom.app p).naturality l.hom
  have h₂ := congr_app ((j).hom.naturality i.hom) (U.obj y)
  dsimp at h₁ h₂ ⊢
  rw [← cancel_mono (F.map (p ◁ l.hom)), ← h₁, ← cancel_mono (F.map (i.hom ▷ U.obj y)),
    Category.assoc, ← h₂, hj, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc,
    ← Functor.map_comp, ← tensorHom_def', ← Functor.map_comp, Category.assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.comp_id]

end CatLib.ExteriorTensorator

namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory (C × D)] [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)
variable [T.tensor.obj.Monoidal] (F : P ⥤ A) [F.Linear k] [PreservesFiniteColimits F]
    (G : C × D ⥤ A) [G.Monoidal] (e : T.tensor.obj ⋙ F ≅ G)
local notation "rex" => rightExactLinear k P A

variable [∀ X : A, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : A, PreservesFiniteColimits (tensorRight X)] in
omit [MonoidalCategory (C × D)] [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] in
/-- The functor `F(-) ⊗ F(-)` is separately right exact and linear. -/
theorem tensorPre_bilinear : IsRightExactBilinear (k := k) (curriedTensorPre F) := by
  constructor
  · intro x
    change rex (F ⋙ tensorLeft (F.obj x))
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
  · intro y
    change rex (F ⋙ tensorRight (F.obj y))
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩

variable [∀ X : P, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : P, PreservesFiniteColimits (tensorRight X)] in
omit [MonoidalCategory (C × D)] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The functor `F(- ⊗ -)` is separately right exact and linear. -/
theorem tensorPost_bilinear : IsRightExactBilinear (k := k) (curriedTensorPost F) := by
  constructor
  · intro x
    change rex (tensorLeft x ⋙ F)
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
  · intro y
    change rex (tensorRight y ⋙ F)
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩

variable [RigidCategory P] [RigidCategory A]

/-- The isomorphism defining the descended tensorator. -/
def tensoratorOfExterior (i : T.tensor.obj ⋙ F ≅ G) : curriedTensorPre F ≅ curriedTensorPost F := by
  exact T.extend₂Iso (tensorPre_bilinear F) (tensorPost_bilinear F)
    (ExteriorTensorator.comparison T.tensor.obj F G i)

@[reassoc]
theorem tensoratorOfExterior_app (x y : C × D) :
    ((T.tensoratorOfExterior F G e).hom.app (T.tensor.obj.obj x)).app (T.tensor.obj.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ T.tensor.obj x y) := by
  simp [tensoratorOfExterior, extend₂Iso]

set_option backward.defeqAttrib.useBackward true in
/-- The tensorator on any two objects presented by isomorphisms to exterior products. -/
theorem tensoratorOfExterior_app_iso {x y : C × D} {p q : P}
    (i : p ≅ T.tensor.obj.obj x) (j : q ≅ T.tensor.obj.obj y) :
    ((T.tensoratorOfExterior F G e).hom.app p).app q =
      ((F.map i.hom ≫ e.hom.app x) ⊗ₘ (F.map j.hom ≫ e.hom.app y)) ≫
      μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ T.tensor.obj x y ≫ (i.inv ⊗ₘ j.inv)) := by
  exact ExteriorTensorator.app_iso T.tensor.obj F G e (T.tensoratorOfExterior F G e)
    (T.tensoratorOfExterior_app F G e) i j

end CatLib.DeligneTensorProduct

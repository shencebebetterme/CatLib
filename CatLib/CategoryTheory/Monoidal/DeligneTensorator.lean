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
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory (C × D)] [MonoidalCategory P] [RigidCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)
variable [T.tensor.obj.Monoidal] (F : P ⥤ A) [F.Linear k] [PreservesFiniteColimits F]
    (G : C × D ⥤ A) [G.Monoidal] (e : T.tensor.obj ⋙ F ≅ G)
local notation "rex" => rightExactLinear k P A

omit [MonoidalCategory (C × D)] [MonoidalCategory P] [RigidCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] in
/-- The functor `F(-) ⊗ F(-)` is separately right exact and linear. -/
theorem tensorPre_bilinear : IsRightExactBilinear (k := k) (curriedTensorPre F) := by
  constructor
  · intro x
    change rex (F ⋙ tensorLeft (F.obj x))
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
  · intro y
    change rex (F ⋙ tensorRight (F.obj y))
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩

omit [MonoidalCategory (C × D)] [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The functor `F(- ⊗ -)` is separately right exact and linear. -/
theorem tensorPost_bilinear : IsRightExactBilinear (k := k) (curriedTensorPost F) := by
  constructor
  · intro x
    change rex (tensorLeft x ⋙ F)
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
  · intro y
    change rex (tensorRight y ⋙ F)
    exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩

/-- The isomorphism defining the descended tensorator. -/
def tensoratorOfExterior (i : T.tensor.obj ⋙ F ≅ G) : curriedTensorPre F ≅ curriedTensorPost F := by
  let pre : T.restrict₂ (curriedTensorPre F) ≅ curriedTensorPre G := by
    exact curriedTensorPreFunctor.mapIso i
  let post : T.restrict₂ (curriedTensorPost F) ≅ curriedTensorPost G := by
    exact (postcompose₂.obj F).mapIso (curriedTensorPreIsoPost T.tensor.obj) ≪≫ curriedTensorPostFunctor.mapIso i
  exact T.extend₂Iso (tensorPre_bilinear F) (tensorPost_bilinear F)
    (pre ≪≫ curriedTensorPreIsoPost G ≪≫ post.symm)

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
  have h₁ := ((T.tensoratorOfExterior F G e).hom.app p).naturality j.hom
  have h₂ := congr_app ((T.tensoratorOfExterior F G e).hom.naturality i.hom) (T.tensor.obj.obj y)
  dsimp at h₁ h₂ ⊢
  rw [← cancel_mono (F.map (p ◁ j.hom)), ← h₁, ← cancel_mono (F.map (i.hom ▷ T.tensor.obj.obj y)),
    Category.assoc, ← h₂, tensoratorOfExterior_app, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc,
    ← Functor.map_comp, ← tensorHom_def', ← Functor.map_comp, Category.assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.comp_id]

end CatLib.DeligneTensorProduct

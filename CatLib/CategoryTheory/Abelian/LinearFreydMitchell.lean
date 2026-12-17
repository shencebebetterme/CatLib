/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:18:23 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.FreydMitchell
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The linear Freyd–Mitchell embedding (EGNO, Remark 1.3.9)

An additive functor from a k-linear category to R-modules carries a second
scalar action on each object, given by the images of scalar endomorphisms.
The two actions commute, so we can regard the images as modules over k ⊗[ℤ] R.
The underlying abelian groups and maps are unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped ModuleCat.Algebra

universe w v u t s

namespace CatLib.LinearFreydMitchell

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] {R : Type t} [Ring R]
  (F : C ⥤ ModuleCat.{s} R) [F.Additive]

/-- The action of the source scalars on the underlying abelian group. -/
def scalarAction (X : C) : k →+* End ((forget₂ _ AddCommGrpCat).obj (F.obj X)) where
  toFun a := .of ((forget₂ _ AddCommGrpCat).map (F.map (a • 𝟙 X)))
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' a b := by ext; simp [add_smul]
  map_mul' a b := by
    apply End.ext
    change (forget₂ _ AddCommGrpCat).map (F.map ((a * b) • 𝟙 X)) =
      (forget₂ _ AddCommGrpCat).map (F.map (b • 𝟙 X)) ≫
      (forget₂ _ AddCommGrpCat).map (F.map (a • 𝟙 X))
    rw [← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Category.comp_id, mul_smul]

/-- The joint action of scalars and the original module ring. -/
def action (X : C) : (k ⊗[ℤ] R) →+* End ((forget₂ _ AddCommGrpCat).obj (F.obj X)) :=
  letI : Algebra ℤ (End ((forget₂ _ AddCommGrpCat).obj (F.obj X))) := Ring.toIntAlgebra _
  (Algebra.TensorProduct.lift (scalarAction k F X).toIntAlgHom (F.obj X).smul.toIntAlgHom
    (fun a r => by
      apply End.ext
      exact (ModuleCat.smul_naturality (F.map (a • 𝟙 X)) r).symm)).toRingHom

theorem action_tmul (X : C) (a : k) (r : R) (x : F.obj X) :
    (action k F X (a ⊗ₜ[ℤ] r)).asHom x = F.map (a • 𝟙 X) (r • x) := rfl

theorem action_naturality {X Y : C} (f : X ⟶ Y) (z : k ⊗[ℤ] R) :
    (forget₂ _ AddCommGrpCat).map (F.map f) ≫ (action k F Y z).asHom =
      (action k F X z).asHom ≫ (forget₂ _ AddCommGrpCat).map (F.map f) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, End.add_asHom, Preadditive.add_comp,
      Preadditive.comp_add, hx, hy]
  | tmul a r =>
    have h : F.map f ≫ F.map (a • 𝟙 Y) = F.map (a • 𝟙 X) ≫ F.map f := by
      simp [← F.map_comp]
    ext x
    change F.obj X at x
    change F.map (a • 𝟙 Y) (r • F.map f x) = F.map f (F.map (a • 𝟙 X) (r • x))
    rw [← map_smul]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (r • x)

/-- Regard an additive functor as a k-linear functor into modules over a k-algebra. -/
def lift : C ⥤ ModuleCat.{s} (k ⊗[ℤ] R) where
  obj X := ModuleCat.mkOfSMul (action k F X)
  map f := ModuleCat.homMk ((forget₂ (ModuleCat R) AddCommGrpCat).map (F.map f))
    (action_naturality k F f)
  map_id X := by
    ext x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.map_id X)) x
  map_comp f g := by
    ext x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.map_comp f g)) x

instance [F.Faithful] : (lift k F).Faithful := by
  constructor
  intro X Y f g h
  apply F.map_injective
  ext x
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- Any morphism of the lifted modules respects the original R-action. -/
def underlyingMap {X Y : C} (f : (lift k F).obj X ⟶ (lift k F).obj Y) :
    F.obj X ⟶ F.obj Y :=
  ModuleCat.ofHom
    { toFun := fun x => f x
      map_add' := fun x y => f.hom.map_add x y
      map_smul' := fun r x => by
        have h := f.hom.map_smul ((1 : k) ⊗ₜ[ℤ] r) x
        change f (F.map ((1 : k) • 𝟙 X) (r • x)) =
          F.map ((1 : k) • 𝟙 Y) (r • (show F.obj Y from f x)) at h
        simpa using! h }

instance [F.Full] : (lift k F).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := F.map_surjective (underlyingMap k F f)
    refine ⟨g, ?_⟩
    ext x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) x

instance : (lift k F).Additive where
  map_add := by
    intro X Y f g
    ext x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (F.map_add (f := f) (g := g))) x

instance : Functor.Linear k (lift k F) := by
  rw [Functor.linear_iff]
  intro X a
  ext x
  change F.map (a • 𝟙 X) x = F.map (a • 𝟙 X) ((1 : R) • (show F.obj X from x))
  rw [one_smul]

instance [PreservesFiniteLimits F] : PreservesFiniteLimits (lift k F) := by
  have : PreservesFiniteLimits (lift k F ⋙ forget₂ _ AddCommGrpCat) :=
    inferInstanceAs (PreservesFiniteLimits (F ⋙ forget₂ _ AddCommGrpCat))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

instance [PreservesFiniteColimits F] : PreservesFiniteColimits (lift k F) := by
  have : PreservesFiniteColimits (forget₂ (ModuleCat.{s} R) AddCommGrpCat) :=
    ⟨fun J _ _ => ModuleCat.forget₂PreservesColimitsOfShape.{s} _ J⟩
  have : PreservesFiniteColimits (forget₂ (ModuleCat.{s} (k ⊗[ℤ] R)) AddCommGrpCat) :=
    ⟨fun J _ _ => ModuleCat.forget₂PreservesColimitsOfShape.{s} _ J⟩
  have : PreservesFiniteColimits (lift k F ⋙ forget₂ _ AddCommGrpCat) :=
    inferInstanceAs (PreservesFiniteColimits (F ⋙ forget₂ _ AddCommGrpCat))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

end CatLib.LinearFreydMitchell

/-- EGNO Remark 1.3.9. Linear Freyd–Mitchell over any commutative base ring. -/
theorem CatLib.linear_freyd_mitchell (k : Type w) [CommRing k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] :
    ∃ (A : Type (max u v w)) (_ : Ring A) (_ : Algebra k A)
      (F : C ⥤ ModuleCat.{max u v} A), F.Full ∧ F.Faithful ∧ Functor.Linear k F ∧
        PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  let F := Abelian.FreydMitchell.functor C
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  exact ⟨_, _, _, LinearFreydMitchell.lift k F, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

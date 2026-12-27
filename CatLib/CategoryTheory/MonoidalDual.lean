/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.FrobeniusTransformations
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section
/-! # Monoidal natural transformations and duals -/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Functor.Braided

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

/-- A braided monoidal functor carries the endomorphism `η ≫ β ≫ ε` of the unit object attached
to an exact pairing `(X, Y)`, the dimension of `X`, to the one attached to the image pairing
`(F.obj X, F.obj Y)` of `CatLib.mapExactPairing`, between the unit
comparisons of the functor. -/
theorem map_coevaluation_braiding_evaluation (X Y : C) [ExactPairing X Y] :
    ε F ≫ F.map (η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y) ≫ η F =
      (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
        μ F Y X ≫ F.map (ε_ X Y) ≫ η F := by
  simp only [Functor.map_comp, Functor.map_braiding, Category.assoc]

end Functor.Braided

namespace NatTrans.IsMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- A monoidal natural transformation commutes with the inverse unit comparisons. -/
theorem app_unit_comp_η : τ.app (𝟙_ C) ≫ η G = η F :=
  (CatLib.IsComonoidal.ofMonoidal τ).counit

/-- A monoidal natural transformation commutes with the inverse tensor comparisons. -/
theorem app_tensor_comp_δ (X Y : C) :
    τ.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) :=
  (CatLib.IsComonoidal.ofMonoidal τ).tensor X Y

/-- The component at `X` of a monoidal natural transformation between monoidal functors is an
isomorphism as soon as `X` has a right dual `Y`. -/
theorem isIso_app_of_exactPairing (X Y : C) [ExactPairing X Y] : IsIso (τ.app X) := by
  let _ := CatLib.IsComonoidal.ofMonoidal τ
  exact CatLib.isIso_app_of_pairing τ X Y

/-- Every component of a monoidal natural transformation between monoidal functors out of a
right rigid monoidal category is an isomorphism. -/
theorem isIso_app_of_rightRigid [RightRigidCategory C] (X : C) : IsIso (τ.app X) :=
  isIso_app_of_exactPairing τ X Xᘁ

/-- A monoidal natural transformation between monoidal functors out of a right rigid monoidal
category is a natural isomorphism. -/
theorem isIso_of_rightRigid [RightRigidCategory C] : IsIso τ :=
  let _ := CatLib.IsComonoidal.ofMonoidal τ
  CatLib.isIso_of_monoidal_comonoidal τ

end NatTrans.IsMonoidal

namespace LaxMonoidalFunctor

/-- A morphism of lax monoidal functors is an isomorphism as soon as its underlying natural
transformation is one. -/
theorem isIso_of_isIso_hom {F G : LaxMonoidalFunctor C D} (f : F ⟶ G)
    (h : IsIso (C := C ⥤ D) (X := F.toFunctor) (Y := G.toFunctor) f.hom) : IsIso f := by
  have : NatTrans.IsMonoidal (asIso (X := F.toFunctor) (Y := G.toFunctor) f.hom).hom :=
    f.isMonoidal
  exact (isoMk (asIso (X := F.toFunctor) (Y := G.toFunctor) f.hom)).isIso_hom

/-- A monoidal natural transformation between monoidal functors out of a right rigid category
is an isomorphism of lax monoidal functors. -/
theorem isIso_of_rightRigid [RightRigidCategory C] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (f : LaxMonoidalFunctor.of F ⟶ LaxMonoidalFunctor.of G) : IsIso f := by
  have hτ : NatTrans.IsMonoidal (F₁ := F) (F₂ := G) f.hom := f.isMonoidal
  exact isIso_of_isIso_hom f (NatTrans.IsMonoidal.isIso_of_rightRigid (F := F) (G := G) f.hom)

end LaxMonoidalFunctor

end CategoryTheory

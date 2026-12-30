/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:40:52 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Iso
public import CatLib.TensorCategory.Unitary.RestrictAction
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Unitary crossings of the acting endofunctors -/

@[expose] public section
namespace CatLib.Unitary.Modules.DaggerAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite RelativeHalfBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {A E M : Type*} [Category* A] [Category* E] [Category* M]
  [MonoidalCategory A] [MonoidalCategory E] [DaggerCategory A] [DaggerCategory E]
  [DaggerCategory M] [MonoidalLeftAction E M] [DaggerAction E M]

/-- A unitary crossing of two acting objects induces unitary comparisons
between the two orders of action, pointwise on every module object. -/
theorem crossing {J : A ⥤ E} [J.Monoidal] (u : IsUnitary J)
    {X Y : A} {s : X ⊗ Y ≅ Y ⊗ X} (h : IsUnitaryIso s) (m : M) :
    IsUnitaryIso ((mapCrossing (J ⋙ curriedActionMop E M) s).unmop.app m) := by
  let x := J.obj X
  let y := J.obj Y
  change dagger (((αₗ x y m).inv ≫ μ J X Y ⊵ₗ m) ≫
    J.map s.hom ⊵ₗ m ≫ (δ J Y X ⊵ₗ m ≫ (αₗ y x m).hom)) =
    (((αₗ y x m).inv ≫ μ J Y X ⊵ₗ m) ≫ J.map s.inv ⊵ₗ m) ≫
      (δ J X Y ⊵ₗ m ≫ (αₗ x y m).hom)
  simp only [DaggerCategory.dagger_comp, acting, (assoc x y m).dagger_inv,
    (assoc y x m).dagger_hom, ← u.map, h.dagger_hom,
    show dagger (δ J Y X) = μ J Y X from (IsUnitaryIso.symm
      (e := Functor.Monoidal.μIso J Y X) (u.tensor Y X)), u.tensor,
    Category.assoc]

end CatLib.Unitary.Modules.DaggerAction

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:17:54 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.CategoryTheory.Homological.Bar.Monadic
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Monad
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Comparison in the category of central monad modules

In the terminology of Gainutdinov–Haferkamp–Schweigert, the object
corresponding to a half-braiding in (3.23) carries the action of the
central monad given by the counit of the free center adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear

local notation "H" => Monad.comparison (HopfDouble.Relative.adjunction p)
local notation "T" => Adjunction.toMonad (HopfDouble.Relative.adjunction p)

/-- The module complex of GHS, Definition 2.9 and (3.26). -/
abbrev moduleComplex :=
  CatLib.Bar.complex (T).adj.counit ((H).obj A) k ((H).obj B)

/-- GHS Theorem 3.11, in the Eilenberg–Moore category itself. -/
def moduleComparisonIso :
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj
      (moduleComplex k p A B) ≅ complex k p A B :=
  ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).mapIso
      (CatLib.Bar.monadicIso p.adjunction k A B).symm ≪≫
    comparisonIso k p A B

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The initial action on a central coefficient is given by its
half-braiding under the universal family. -/
theorem module_action (X : C) :
    (p A.1).part.app X ≫ F.obj X ◁ ((H).obj A).a = (A.2.β X).hom :=
  p.counit_spec A X

end CatLib.DavydovYetter.Bar

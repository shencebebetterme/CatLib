/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:23:25 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.BaseChange
public import CatLib.TensorCategory.DavydovYetter.Bifunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The adjunction for Davydov–Yetter complexes

A categorical form of the corollary to GHS Theorem 4.11, with arbitrary
central coefficients. The right adjoint applied to the unit carries the
canonical half-braiding given by the two projection isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [RigidCategory C] [RightRigidCategory D] {R : D ⥤ C}

open RelativeCenter
variable (k : Type*) [CommRing k]
  [Preadditive C] [Preadditive D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [Linear k C] [Linear k D] [MonoidalLinear k C] [MonoidalLinear k D]
  [F.Additive] [F.Linear k] (a : F ⊣ R)
  (p : HopfDouble.Relative F) (q : HopfDouble.Relative (𝟭 C))
  (A : RelativeCenter (𝟭 C)) (B : RelativeCenter F)

local notation "J" => 𝟙_ (RelativeCenter F)
local notation "I" => 𝟙_ (RelativeCenter (𝟭 C))

/-- Adjunction on central bar cochains. -/
def barAdjunctionIso :
    CatLib.Bar.complex (comonad q).ε A k ((centralLift a).obj B) ≅
      CatLib.Bar.complex (comonad p).ε ((centralPush F).obj A) k B :=
  (interchange p q a).adjointIso k (pushAdjunction a) A B

/-- Passing the right adjoint through the Davydov–Yetter complex. -/
def adjunctionIso :
    complex k q A ((centralLift a).obj B) ≅ complex k p ((centralPush F).obj A) B :=
  (comparisonIso k q A ((centralLift a).obj B)).symm ≪≫
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).mapIso
      (barAdjunctionIso k a p q A B) ≪≫ comparisonIso k p ((centralPush F).obj A) B

/-- The canonical central coefficient of a tensor functor with right adjoint. -/
abbrev coregular (a : F ⊣ R) := (centralLift a).obj (𝟙_ (RelativeCenter F))

/-- The corollary to GHS Theorem 4.11, for any tensor functor with right
adjoint and the indicated centralizers. -/
def coregularIso :
    complex k p J J ≅ complex k q I (coregular a) :=
  (complexFunctor k p).mapIso (Iso.prod (pushUnit F).op (Iso.refl (J))) ≪≫
    (adjunctionIso k a p q (I) (J)).symm

/-- The induced isomorphism on cohomology in every degree. -/
def coregularEquiv (n : ℕ) :
    (complex k p J J).homology n ≃ₗ[k] (complex k q I (coregular a)).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (coregularIso k a p q)).toLinearEquiv

end CatLib.DavydovYetter.Bar

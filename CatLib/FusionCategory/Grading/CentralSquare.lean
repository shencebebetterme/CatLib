/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:52:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Central compatibility of a comparison of markings -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {J : B ⥤ C} {K : B ⥤ D}

/-- Transport along a tensor functor agrees, via the marking comparison,
with the target crossings. Neither marking needs to be strict. -/
def PreservesHalfBraiding (F : C ⥤ D) [F.Monoidal] (i : J ⋙ F ≅ K)
    (b : ∀ T, HalfBraiding (J.obj T)) (c : ∀ T, HalfBraiding (K.obj T)) : Prop :=
  ∀ T x, μ F (J.obj T) x ≫ F.map ((b T).β x).hom ≫ δ F x (J.obj T) ≫
      F.obj x ◁ i.hom.app T = i.hom.app T ▷ F.obj x ≫ ((c T).β (F.obj x)).hom

end CatLib

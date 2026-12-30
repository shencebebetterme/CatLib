/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:32:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Transporting a monoid augmentation through a tensor square -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    {F : A ⥤ B} {U : B ⥤ D} {V : A ⥤ C} {G : C ⥤ D}
    [F.LaxMonoidal] [U.LaxMonoidal] [V.LaxMonoidal] [G.LaxMonoidal] [IsIso (ε G)]

/-- A monoidal comparison between two composites carries an augmentation of
`V(M)` to one of `U(F(M))`. Only the functor carrying the augmentation needs
an invertible unit comparison. -/
def mapAugmentation (α : F ⋙ U ⟶ V ⋙ G) [α.IsMonoidal] (M : Mon A)
    (χ : V.mapMon.obj M ⟶ Mon.trivial C) :
    U.mapMon.obj (F.mapMon.obj M) ⟶ Mon.trivial D :=
  let := G.monObjObj (𝟙_ C)
  (Functor.mapMonCompIso (F := F) (G := U)).inv.app M ≫
    (Functor.mapMonNatTrans α).app M ≫
      (Functor.mapMonCompIso (F := V) (G := G)).hom.app M ≫
        G.mapMon.map χ ≫ (Mon.mkIso' (asIso (ε G))).inv

end CatLib

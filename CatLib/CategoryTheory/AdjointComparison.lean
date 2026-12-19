/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:57:56 +08:00
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Transporting right adjoints around an equivalence square -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Functor
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
set_option backward.isDefEq.respectTransparency false

/-- If two left adjoints agree under equivalences of source and target,
then their right adjoints agree under the same equivalences. -/
def conjugateRightAdjoint {L : A ⥤ C} {R : C ⥤ A} {F : B ⥤ D} {G : D ⥤ B}
    (E : A ≌ B) (H : C ≌ D) (a : L ⊣ R) (d : F ⊣ G) (e : E.functor ⋙ F ≅ L ⋙ H.functor) :
    G ≅ H.inverse ⋙ R ⋙ E.functor := by
  let u : E.inverse ⋙ L ⋙ H.functor ≅ F :=
    isoWhiskerLeft E.inverse e.symm ≪≫ isoWhiskerRight E.counitIso F ≪≫ F.leftUnitor
  exact d.rightAdjointUniq ((E.symm.toAdjunction.comp (a.comp H.toAdjunction)).ofNatIsoLeft u)
end CatLib

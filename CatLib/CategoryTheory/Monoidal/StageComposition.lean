/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:14:15 +08:00
-/
module

public import Mathlib.CategoryTheory.CatCommSq
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Pasting monoidal comparisons in a tower

Given an identification of induction in stages and compatible
identifications for both steps, transport the resulting comparison
to the composite functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalQuotient
open CategoryTheory

variable {C D P U V W Z : Type*}
    [Category* C] [Category* D] [Category* P] [Category* U]
    [Category* V] [Category* W] [Category* Z]
    {X : C ⥤ W} {Y : C ⥤ V} {L : V ⥤ U} {M : W ⥤ U}
    {E : C ⥤ D} {R : V ⥤ P} {S : U ⥤ Z} {F : D ⥤ P} {G : P ⥤ Z}
    (a : X ⋙ M ≅ Y ⋙ L) (b : L ⋙ S ≅ R ⋙ G) (c : Y ⋙ R ≅ E ⋙ F)

/-- Paste the two squares vertically and then change the first side. -/
def stageComposition : X ⋙ M ⋙ S ≅ E ⋙ F ⋙ G :=
  letI := CatCommSq.vComp' (show CatCommSq X Y M L from ⟨a⟩)
    (show CatCommSq L R S G from ⟨b⟩)
  CatCommSq.iso X (Y ⋙ R) (M ⋙ S) G ≪≫ Functor.isoWhiskerRight c G ≪≫
    Functor.associator E F G

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
    [MonoidalCategory U] [MonoidalCategory V] [MonoidalCategory W] [MonoidalCategory Z]
    [X.LaxMonoidal] [Y.LaxMonoidal] [L.LaxMonoidal] [M.LaxMonoidal]
    [E.LaxMonoidal] [R.LaxMonoidal] [S.LaxMonoidal] [F.LaxMonoidal] [G.LaxMonoidal]
    [a.hom.IsMonoidal] [b.hom.IsMonoidal] [c.hom.IsMonoidal]

instance stageComposition_monoidal : (stageComposition a b c).hom.IsMonoidal := by
  exact inferInstanceAs (NatTrans.IsMonoidal
    (((Functor.associator X M S).inv ≫ Functor.whiskerRight a.hom S ≫
      (Functor.associator Y L S).hom ≫ Functor.whiskerLeft Y b.hom ≫
      (Functor.associator Y R G).inv) ≫ Functor.whiskerRight c.hom G ≫
      (Functor.associator E F G).hom))

end CatLib.MonoidalQuotient

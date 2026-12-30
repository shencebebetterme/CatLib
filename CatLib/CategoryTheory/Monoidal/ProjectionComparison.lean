/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:41:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StageProjection

/-! # Compatibility with the two quotient projections

A comparison verified after passing to an equivalent common source
respects the original projections. The resulting transformation is unique
when the direct projection has epimorphic components.
-/

@[expose] public section
namespace CatLib.MonoidalQuotient
open CategoryTheory

variable {C D P V W U Z : Type*}
    [Category* C] [Category* D] [Category* P] [Category* V]
    [Category* W] [Category* U] [Category* Z]
    {A : V ⥤ C} {B : W ⥤ C} {L : Z ⥤ D} {M : U ⥤ Z}
    {H : U ⥤ V} {E : V ⥤ D} {F : C ⥤ D} {G : D ⥤ P}
    {K : C ⥤ P} {J : Z ⥤ P} {T : W ⥤ P} (e : U ≌ W)
    (r : e.functor ⋙ B ⟶ H ⋙ A) (s : H ⋙ E ⟶ M ⋙ L)
    (a : K ⟶ F ⋙ G) (p : A ⋙ F ⟶ E) (q : L ⋙ G ⟶ J) (t : B ⋙ K ⟶ T)
    (x : e.functor ⋙ T ≅ M ⋙ J)
    (w : ∀ Y, t.app (e.functor.obj Y) ≫ x.hom.app Y = (stageProjection r s a p q).app Y)

include w in
/-- Evaluate the comparison on an object of the original category,
using any chosen identification of its intermediate carrier. -/
theorem projection_compareThrough (X : W) (Y : V) (z : B.obj X ⟶ A.obj Y)
    (g : Y ⟶ H.obj (e.inverse.obj X))
    (c : z ≫ A.map g = B.map (e.counitInv.app X) ≫ r.app (e.inverse.obj X)) :
    t.app X ≫ (compareThrough e x).hom.app X =
      K.map z ≫ a.app (A.obj Y) ≫ G.map (p.app Y) ≫
        G.map (E.map g ≫ s.app (e.inverse.obj X)) ≫ q.app (M.obj (e.inverse.obj X)) := by
  have n : K.map (B.map (e.counitInv.app X)) ≫ t.app (e.functor.obj (e.inverse.obj X)) =
      t.app X ≫ T.map (e.counitInv.app X) := t.naturality _
  have m : K.map (A.map g) ≫ a.app (A.obj (H.obj (e.inverse.obj X))) =
      a.app (A.obj Y) ≫ G.map (F.map (A.map g)) := a.naturality _
  have p' : F.map (A.map g) ≫ p.app (H.obj (e.inverse.obj X)) =
      p.app Y ≫ E.map g := p.naturality _
  simp only [compareThrough, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Equivalence.invFunIdAssoc_inv_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id]
  rw [← Category.assoc, ← n, Category.assoc, w, stageProjection_app,
      ← Category.assoc, ← K.map_comp, ← c, K.map_comp, Category.assoc,
      ← Category.assoc (K.map (A.map g)), m, Category.assoc,
      ← Category.assoc (G.map (F.map (A.map g))), ← G.map_comp, p',
      G.map_comp, Category.assoc, G.map_comp, Category.assoc]

end CatLib.MonoidalQuotient

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:55:52 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Pasting the projections of two successive quotients

The two comparison squares need not commute strictly. The projection
from the ambient functor to the result of the two steps is monoidal
whenever the two original projections and the comparisons are.
-/

@[expose] public section
namespace CatLib.MonoidalQuotient
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C D P V W U Z : Type*}
    [Category* C] [Category* D] [Category* P] [Category* V]
    [Category* W] [Category* U] [Category* Z]
    {A : V ⥤ C} {B : W ⥤ C} {L : Z ⥤ D}
    {R : U ⥤ W} {M : U ⥤ Z} {H : U ⥤ V} {E : V ⥤ D}
    {F : C ⥤ D} {G : D ⥤ P} {K : C ⥤ P} {J : Z ⥤ P}
    (r : R ⋙ B ⟶ H ⋙ A) (s : H ⋙ E ⟶ M ⋙ L)
    (a : K ⟶ F ⋙ G) (p : A ⋙ F ⟶ E) (q : L ⋙ G ⟶ J)

/-- Compare the ambient functor to the two successive quotients. -/
def stageProjection : (R ⋙ B) ⋙ K ⟶ M ⋙ J :=
  Functor.whiskerRight r K ≫
    Functor.whiskerLeft (H ⋙ A) a ≫
    (Functor.associator H A (F ⋙ G)).hom ≫
    Functor.whiskerLeft H ((Functor.associator A F G).inv ≫ Functor.whiskerRight p G) ≫
    (Functor.associator H E G).inv ≫ Functor.whiskerRight s G ≫
    (Functor.associator M L G).hom ≫ Functor.whiskerLeft M q

theorem stageProjection_app (X : U) :
    (stageProjection r s a p q).app X = K.map (r.app X) ≫ a.app (A.obj (H.obj X)) ≫
      G.map (p.app (H.obj X)) ≫ G.map (s.app X) ≫ q.app (M.obj X) := by
  simp only [stageProjection,NatTrans.comp_app,Functor.associator_hom_app,
    Functor.associator_inv_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
    Functor.comp_obj,Category.id_comp]

/-- It suffices to check the character after the first projection at the
relative algebra and the second projection at the regular module. -/
theorem stageProjection_unit [MonoidalCategory U] [MonoidalCategory W]
    [MonoidalCategory Z] [MonoidalCategory P] [R.LaxMonoidal]
    [M.LaxMonoidal] [J.LaxMonoidal]
    (χ : K.obj (B.obj (𝟙_ W)) ⟶ 𝟙_ P)
    (v : F.obj (A.obj (H.obj (𝟙_ U))) ⟶ L.obj (𝟙_ Z))
    (h : v ≫ L.map (ε M) = p.app (H.obj (𝟙_ U)) ≫ s.app (𝟙_ U))
    (w : K.map (B.map (ε R) ≫ r.app (𝟙_ U)) ≫ a.app (A.obj (H.obj (𝟙_ U))) ≫
      G.map v ≫ q.app (𝟙_ Z) = χ ≫ ε J) :
    K.map (B.map (ε R)) ≫ (stageProjection r s a p q).app (𝟙_ U) = χ ≫ ε (M ⋙ J) := by
  rw [stageProjection_app,comp_ε,← Category.assoc χ,← w]
  simp only [Category.assoc,← q.naturality,Functor.comp_map,← Functor.map_comp_assoc,h]

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
    [MonoidalCategory U] [MonoidalCategory V] [MonoidalCategory W] [MonoidalCategory Z]
    [A.LaxMonoidal] [B.LaxMonoidal] [L.LaxMonoidal] [R.LaxMonoidal]
    [M.LaxMonoidal] [H.LaxMonoidal] [E.LaxMonoidal] [F.LaxMonoidal]
    [G.LaxMonoidal] [K.LaxMonoidal] [J.LaxMonoidal]
    [r.IsMonoidal] [s.IsMonoidal] [a.IsMonoidal] [p.IsMonoidal] [q.IsMonoidal]

instance stageProjection_monoidal : (stageProjection r s a p q).IsMonoidal := by
  unfold stageProjection
  infer_instance

/-- Express a comparison on a common source over the source of the
direct functor, using the inverse equivalence to the common source. -/
def compareThrough (e : U ≌ W) {T : W ⥤ P} (b : e.functor ⋙ T ≅ M ⋙ J) :
    T ≅ (e.inverse ⋙ M) ⋙ J :=
  (e.invFunIdAssoc T).symm ≪≫ Functor.isoWhiskerLeft e.inverse b ≪≫
    (Functor.associator e.inverse M J).symm

instance compareThrough_monoidal (e : U ≌ W) [e.functor.Monoidal]
    [e.inverse.Monoidal] [e.IsMonoidal] {T : W ⥤ P} [T.LaxMonoidal]
    (b : e.functor ⋙ T ≅ M ⋙ J) [b.hom.IsMonoidal] :
    (compareThrough e b).hom.IsMonoidal := by
  let : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  simp only [compareThrough,Equivalence.invFunIdAssoc,Iso.trans_hom,Iso.symm_hom,
    Iso.trans_inv,Iso.symm_inv,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_inv]
  infer_instance

end CatLib.MonoidalQuotient

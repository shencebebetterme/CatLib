/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:03:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! # Lifting a comparison of successive quotients to free functors

Suppose the direct and the two successive quotients are identified, and
suppose functors into the two quotient categories realize the given ambient
functors. A fully faithful comparison at the last stage determines a unique
monoidal identification of the two factorizations into that category.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalQuotient
open CategoryTheory

variable {C D P W Z : Type*}
    [Category* C] [Category* D] [Category* P] [Category* W] [Category* Z]
    {L : C ⥤ W} {R : D ⥤ Z} {T : W ⥤ P} {N : W ⥤ Z}
    {F : C ⥤ D} {G : D ⥤ P} {K : C ⥤ P} {J : Z ⥤ P}
    (b : T ≅ N ⋙ J) (l : L ⋙ T ≅ K) (a : K ≅ F ⋙ G) (r : R ⋙ J ≅ G)

/-- The comparison after postcomposing by the last quotient functor. -/
def freeComparison : (L ⋙ N) ⋙ J ≅ (F ⋙ R) ⋙ J :=
  Functor.associator L N J ≪≫ Functor.isoWhiskerLeft L b.symm ≪≫
    l ≪≫ a ≪≫ Functor.isoWhiskerLeft F r.symm ≪≫ (Functor.associator F R J).symm

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
    [MonoidalCategory W] [MonoidalCategory Z]
    [L.LaxMonoidal] [R.LaxMonoidal] [T.LaxMonoidal] [N.LaxMonoidal]
    [F.LaxMonoidal] [G.LaxMonoidal] [K.LaxMonoidal] [J.Monoidal]
    [b.hom.IsMonoidal] [l.hom.IsMonoidal] [a.hom.IsMonoidal] [r.hom.IsMonoidal]

instance freeComparison_monoidal : (freeComparison b l a r).hom.IsMonoidal := by
  simp only [freeComparison,Iso.trans_hom,Functor.isoWhiskerLeft_hom,Iso.symm_hom]
  infer_instance

/-- There is exactly one monoidal isomorphism of the free functors
inducing the prescribed comparison after the last step. -/
theorem existsUnique_freeComparison [J.Full] [J.Faithful] :
    ∃! e : L ⋙ N ≅ F ⋙ R, e.hom.IsMonoidal ∧
      Functor.whiskerRight e.hom J = (freeComparison b l a r).hom :=
  existsUnique_monoidalIso_of_whiskerRight J (freeComparison b l a r)

end CatLib.MonoidalQuotient

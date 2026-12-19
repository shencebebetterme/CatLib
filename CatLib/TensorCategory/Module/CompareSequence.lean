/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:58:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-! # Simultaneous transport of the arrows of a sequence -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {A B D U V : Type*} [Category* A] [Category* B] [Category* D]
    [Category* U] [Category* V] [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory D] [MonoidalCategory U] [MonoidalCategory V]
    (b : B ≌ U) (d : D ≌ V) [b.functor.Monoidal] [d.functor.Monoidal]
    (F : A ⥤ B) (G : A ⥤ D) (P : A ⥤ U) (Q : A ⥤ V) (T : U ⥤ V)
    [F.Monoidal] [G.Monoidal] [P.Monoidal] [Q.Monoidal] [T.Monoidal]
    (s : F ⋙ b.functor ≅ P) (t : G ⋙ d.functor ≅ Q) (u : P ⋙ T ≅ Q)
    [s.hom.IsMonoidal] [t.hom.IsMonoidal] [u.hom.IsMonoidal]

    {E : Type*} [Category* E] [MonoidalCategory E]
    (Z : B ⥤ E) (Z' : D ⥤ E) (R : U ⥤ E) (S : V ⥤ E)
    [Z.Monoidal] [Z'.Monoidal] [R.Monoidal] [S.Monoidal]
    (f : Z ≅ b.functor ⋙ R) (g : Z' ≅ d.functor ⋙ S) (v : T ⋙ S ≅ R)
    [f.hom.IsMonoidal] [g.hom.IsMonoidal] [v.hom.IsMonoidal]

include s t u f g v in
/-- Transport both arrows through equivalences of the middle categories.
The formula on the composite retains the chosen comparison at the ends. -/
theorem compare_sequence :
    letI : d.inverse.Monoidal := d.inverseMonoidal
    let H := (b.functor ⋙ T) ⋙ d.inverse
    ∃ (i : F ⋙ H ≅ G) (q : Z ≅ H ⋙ Z'), i.hom.IsMonoidal ∧ q.hom.IsMonoidal ∧
      ∀ a, q.hom.app (F.obj a) ≫ Z'.map (i.hom.app a) ≫ g.hom.app (G.obj a) ≫
        S.map (t.hom.app a) = f.hom.app (F.obj a) ≫ R.map (s.hom.app a) ≫
          v.inv.app (P.obj a) ≫ S.map (u.hom.app a) := by
  let : d.inverse.Monoidal := d.inverseMonoidal
  let : d.counitIso.hom.IsMonoidal := inferInstanceAs d.counit.IsMonoidal
  let H := (b.functor ⋙ T) ⋙ d.inverse
  let c : H ⋙ d.functor ≅ b.functor ⋙ T :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ d.counitIso ≪≫ Functor.rightUnitor _
  let : c.hom.IsMonoidal := by
    simp only [c,Iso.trans_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  let w : (F ⋙ H) ⋙ d.functor ≅ G ⋙ d.functor := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F c ≪≫ (Functor.associator F b.functor T).symm ≪≫
    Functor.isoWhiskerRight s T ≪≫ u ≪≫ t.symm
  let : w.hom.IsMonoidal := by
    simp only [w,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  obtain ⟨i,⟨im,hi⟩,_⟩ := existsUnique_monoidalIso_of_whiskerRight d.functor w
  let q : Z ≅ H ⋙ Z' := f ≪≫ Functor.isoWhiskerLeft b.functor v.symm ≪≫
    (Functor.associator b.functor T S).symm ≪≫ Functor.isoWhiskerRight c.symm S ≪≫
    Functor.associator H d.functor S ≪≫ Functor.isoWhiskerLeft H g.symm
  refine ⟨i,q,im,?_,?_⟩
  · simp only [q,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom]
    infer_instance
  intro a
  have h := NatTrans.congr_app hi a
  simp only [w,Functor.whiskerRight_app,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom,NatTrans.comp_app,Functor.associator_hom_app,Functor.associator_inv_app,
    Functor.whiskerLeft_app,Category.id_comp] at h
  simp only [q,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom,NatTrans.comp_app,Functor.associator_hom_app,Functor.associator_inv_app,
    Functor.whiskerLeft_app,Functor.whiskerRight_app,Category.id_comp,Category.assoc]
  erw [g.hom.naturality_assoc,g.inv_hom_id_app_assoc,Functor.comp_map,h]
  simp only [Category.assoc,← S.map_comp,Iso.inv_hom_id_app_assoc,Iso.inv_hom_id_app,Category.comp_id]
  erw [S.map_comp,v.inv.naturality_assoc]
  rfl

end CatLib.ExtensionLift

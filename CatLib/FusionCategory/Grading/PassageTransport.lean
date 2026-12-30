/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:29:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSquareTransport
public import CatLib.CategoryTheory.Monoidal.ChargeSquare
public import CatLib.CategoryTheory.Monoidal.MappedCrossing

/-!
# Crossings between two marked labels

The source and target labels of a crossing can differ. Transport
commutes with composition, and the resulting squares can be tested
before or after a fully faithful monoidal functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorFunctor (factorComposite factorComposite_hom_app)
open CategoryTheory MonoidalCategory PreservesHalfBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B C D A : Type*} [Category* B] [Category* C] [Category* D] [Category* A]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A]
    {J : B ⥤ C} {K : B ⥤ D} {L : B ⥤ A}
    {F : C ⥤ D} [F.Monoidal] {G : D ⥤ A} [G.Monoidal]
    {i : J ⋙ F ≅ K} {j : K ⋙ G ≅ L} {X Y : B} {m : C}

/-- Compatibility of one passage with a comparison of markings. -/
def PreservesPassage (F : C ⥤ D) [F.Monoidal] (i : J ⋙ F ≅ K)
    (s : m ⊗ J.obj X ≅ J.obj Y ⊗ m) (t : F.obj m ⊗ K.obj X ≅ K.obj Y ⊗ F.obj m) : Prop :=
  mapPair F s.hom ≫ i.hom.app Y ▷ F.obj m = F.obj m ◁ i.hom.app X ≫ t.hom

namespace PreservesPassage
variable {s : m ⊗ J.obj X ≅ J.obj Y ⊗ m} {t : F.obj m ⊗ K.obj X ≅ K.obj Y ⊗ F.obj m}
    {r : G.obj (F.obj m) ⊗ L.obj X ≅ L.obj Y ⊗ G.obj (F.obj m)}

theorem mapPair_comp (F : C ⥤ D) [F.Monoidal] (G : D ⥤ A) [G.Monoidal]
    {W U V Z : C} (f : W ⊗ U ⟶ V ⊗ Z) :
    mapPair (F ⋙ G) f = mapPair G (mapPair F f) := by
  simp only [mapPair,Functor.comp_map,comp_μ,comp_δ,G.map_comp,Category.assoc]

theorem mapped (h : PreservesPassage F i s t) (G : D ⥤ A) [G.Monoidal] :
    mapPair G (mapPair F s.hom) ≫ G.map (i.hom.app Y) ▷ G.obj (F.obj m) =
      G.obj (F.obj m) ◁ G.map (i.hom.app X) ≫ mapPair G t.hom := by
  rw [← mapPair_post,← mapPair_pre,h]

theorem trans (h : PreservesPassage F i s t) (q : PreservesPassage G j t r) :
    PreservesPassage (F ⋙ G) (factorComposite i j) s r := by
  rw [PreservesPassage,factorComposite_hom_app,factorComposite_hom_app,mapPair_comp,comp_whiskerRight,whiskerLeft_comp,
    Category.assoc]
  erw [reassoc_of% h.mapped G,q]
  rfl

theorem of_comp_right [G.Faithful] (h : PreservesPassage (F ⋙ G) (factorComposite i j) s r)
    (q : PreservesPassage G j t r) : PreservesPassage F i s t := by
  rw [PreservesPassage,factorComposite_hom_app,factorComposite_hom_app,mapPair_comp,comp_whiskerRight,whiskerLeft_comp,
    Category.assoc] at h
  erw [← q] at h
  apply mapPair_injective G
  apply (cancel_mono (j.hom.app Y ▷ G.obj (F.obj m))).mp
  rw [mapPair_post,mapPair_pre,Category.assoc,Category.assoc]
  exact h

theorem of_comp_left (h : PreservesPassage (F ⋙ G) (factorComposite i j) s r)
    (q : PreservesPassage F i s t) : PreservesPassage G j t r := by
  rw [PreservesPassage,factorComposite_hom_app,factorComposite_hom_app,mapPair_comp,comp_whiskerRight,whiskerLeft_comp,
    Category.assoc] at h
  erw [reassoc_of% q.mapped G] at h
  exact (cancel_epi _).mp h

theorem congr {F' : C ⥤ D} [F'.Monoidal] (a : F' ≅ F) [a.hom.IsMonoidal]
    {t' : F'.obj m ⊗ K.obj X ≅ K.obj Y ⊗ F'.obj m}
    (h : PreservesPassage F i s t) (q : ChargeSquare t' t (a.hom.app m)) :
    PreservesPassage F' (Functor.isoWhiskerLeft J a ≪≫ i) s t' := by
  have n : (a.hom.app m ⊗ₘ a.hom.app (J.obj X)) ≫ mapPair F s.hom =
      mapPair F' s.hom ≫ (a.hom.app (J.obj Y) ⊗ₘ a.hom.app m) := by
    apply (cancel_mono (μ F (J.obj Y) m)).mp
    simp only [mapPair,Category.assoc,δ_μ,Category.comp_id,
      ← NatTrans.IsMonoidal.tensor (τ:=a.hom),← NatTrans.IsMonoidal.tensor_assoc (τ:=a.hom),
      δ_μ_assoc,a.hom.naturality]
  rw [MonoidalCategory.tensorHom_def',MonoidalCategory.tensorHom_def,Category.assoc] at n
  apply (cancel_mono (K.obj Y ◁ a.hom.app m)).mp
  change (_ ≫ (_ ≫ _) ▷ _) ≫ _ = (_ ◁ (_ ≫ _) ≫ _) ≫ _
  rw [Functor.isoWhiskerLeft_hom,Functor.whiskerLeft_app,Functor.whiskerLeft_app,
    whiskerLeft_comp,comp_whiskerRight,Category.assoc,Category.assoc,Category.assoc,
    Category.assoc,← q.eq,← whisker_exchange]
  erw [← reassoc_of% n,h,← whisker_exchange_assoc]

end PreservesPassage
end CatLib

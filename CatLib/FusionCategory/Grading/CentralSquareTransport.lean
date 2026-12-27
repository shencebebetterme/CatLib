/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:54:10 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSquare
public import CatLib.TwoCategory.Gray.Crossing

/-! # Transporting central comparisons of markings

Crossing squares paste under composition. Faithful tensor functors
reflect them and monoidal natural isomorphisms transport them.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeHalfBraiding TwoCategory.Gray
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B C D A : Type*} [Category* B] [Category* C] [Category* D] [Category* A]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A]
    {J : B ⥤ C} {K : B ⥤ D} {L : B ⥤ A}
    {F : C ⥤ D} [F.Monoidal] {G : D ⥤ A} [G.Monoidal]
    {i : J ⋙ F ≅ K} {j : K ⋙ G ≅ L}
    {b : ∀ T, HalfBraiding (J.obj T)} {c : ∀ T, HalfBraiding (K.obj T)}
    {d : ∀ T, HalfBraiding (L.obj T)}

theorem RelativeHalfBraiding.mapCrossing_comp (F : C ⥤ D) [F.Monoidal] (G : D ⥤ A) [G.Monoidal]
    {X Y : C} (a : X ⊗ Y ≅ Y ⊗ X) :
    mapCrossing (F ⋙ G) a = mapCrossing G (mapCrossing F a) := by
  apply Iso.ext
  simp only [mapCrossing_hom,Functor.comp_map,comp_μ,comp_δ,G.map_comp,Category.assoc]

theorem TwoCategory.Gray.Square.of_map {X Y Z W : C} {a : X ⊗ Y ≅ Y ⊗ X}
    {b : Z ⊗ W ≅ W ⊗ Z} {f : X ⟶ Z} {g : Y ⟶ W} [F.Faithful]
    (h : Square (mapCrossing F a) (mapCrossing F b) (F.map f) (F.map g)) :
    Square a b f g := by
  unfold Square at *
  simp only [mapCrossing_hom,Category.assoc,μ_natural_assoc,δ_natural] at h
  apply F.map_injective
  apply (cancel_epi (μ F X Y)).mp
  apply (cancel_mono (δ F W Z)).mp
  simpa only [F.map_comp,Category.assoc] using h

theorem TwoCategory.Gray.Square.mapCrossing_naturality {F' : C ⥤ D} [F'.Monoidal]
    (a : F ≅ F') [a.hom.IsMonoidal] {X Y : C} (v : X ⊗ Y ≅ Y ⊗ X) :
    Square (mapCrossing F v) (mapCrossing F' v) (a.hom.app X) (a.hom.app Y) := by
  unfold Square
  apply (cancel_mono (μ F' Y X)).mp
  simp only [mapCrossing_hom,Category.assoc,δ_μ,Category.comp_id,
    ← NatTrans.IsMonoidal.tensor (τ:=a.hom),← NatTrans.IsMonoidal.tensor_assoc (τ:=a.hom),
    δ_μ_assoc,a.hom.naturality]

namespace PreservesHalfBraiding

theorem square (h : PreservesHalfBraiding F i b c) (T : B) (x : C) :
    Square (mapCrossing F ((b T).β x)) ((c T).β (F.obj x)) (i.hom.app T) (𝟙 _) := by
  simpa only [Square,tensorHom_id,id_tensorHom,mapCrossing_hom,Category.assoc] using (h T x).symm

theorem of_square (h : ∀ (T : B) (x : C),
    Square (mapCrossing F ((b T).β x)) ((c T).β (F.obj x)) (i.hom.app T) (𝟙 _)) :
    PreservesHalfBraiding F i b c := by
  intro T x
  simpa only [Square,tensorHom_id,id_tensorHom,mapCrossing_hom,Category.assoc] using (h T x).symm

/-- The canonical marking isomorphism for the composite of two comparisons. -/
def paste (i : J ⋙ F ≅ K) (j : K ⋙ G ≅ L) : J ⋙ F ⋙ G ≅ L :=
  (Functor.associator J F G).symm ≪≫ Functor.isoWhiskerRight i G ≪≫ j

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A] [F.Monoidal] [G.Monoidal] in
@[simp] theorem paste_app (T : B) :
    (paste i j).hom.app T = G.map (i.hom.app T) ≫ j.hom.app T := by
  simp [paste]

instance [MonoidalCategory B] [J.Monoidal] [K.Monoidal] [L.Monoidal]
    [i.hom.IsMonoidal] [j.hom.IsMonoidal] : (paste i j).hom.IsMonoidal :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator J F G).inv ≫
    Functor.whiskerRight i.hom G ≫ j.hom))

theorem trans (h : PreservesHalfBraiding F i b c) (q : PreservesHalfBraiding G j c d) :
    PreservesHalfBraiding (F ⋙ G) (paste i j) b d := by
  apply of_square
  intro T x
  rw [mapCrossing_comp,paste_app]
  simpa only [Functor.comp_obj,G.map_id,Category.id_comp] using
    ((h.square T x).map G).comp (q.square T (F.obj x))

theorem of_comp_right [G.Faithful] (h : PreservesHalfBraiding (F ⋙ G) (paste i j) b d)
    (q : PreservesHalfBraiding G j c d) : PreservesHalfBraiding F i b c := by
  apply of_square
  intro T x
  apply Square.of_map (F:=G)
  have s := h.square T x
  rw [mapCrossing_comp,paste_app] at s
  have t := (q.square T (F.obj x)).inv (i:=j.app T) (j:=Iso.refl _)
  simpa only [Functor.comp_obj,Iso.app_inv,Iso.refl_inv,Category.assoc,Iso.hom_inv_id_app,Category.comp_id,
    G.map_id] using s.comp t

theorem comp_left_app (h : PreservesHalfBraiding (F ⋙ G) (paste i j) b d)
    (q : PreservesHalfBraiding F i b c) (T : B) (x : C) :
    Square (mapCrossing G ((c T).β (F.obj x))) ((d T).β (G.obj (F.obj x)))
      (j.hom.app T) (𝟙 _) := by
  have s := h.square T x
  rw [mapCrossing_comp,paste_app] at s
  have t := ((q.square T x).inv (i:=i.app T) (j:=Iso.refl _)).map G
  simpa only [Functor.comp_obj,Iso.app_inv,Iso.refl_inv,G.map_id,Category.id_comp,← G.map_comp_assoc,
    Iso.inv_hom_id_app] using t.comp s

theorem congr {F' : C ⥤ D} [F'.Monoidal] (a : F' ≅ F) [a.hom.IsMonoidal]
    (h : PreservesHalfBraiding F i b c) :
    PreservesHalfBraiding F' (Functor.isoWhiskerLeft J a ≪≫ i) b c := by
  apply of_square
  intro T x
  have s := (Square.mapCrossing_naturality a ((b T).β x)).comp (h.square T x)
  have t : Square ((c T).β (F.obj x)) ((c T).β (F'.obj x))
      (𝟙 _) (a.inv.app x) := by
    rw [Square,id_tensorHom,tensorHom_id]
    exact (c T).naturality _
  simpa only [Category.comp_id,Iso.hom_inv_id_app,Iso.trans_hom,NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom,Functor.whiskerLeft_app] using s.comp t

end PreservesHalfBraiding
end CatLib

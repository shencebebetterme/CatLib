/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:04:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSquareTransport
public import CatLib.FusionCategory.Grading.CentralMarking

/-! # Pulling a central marking back through a fully faithful tensor functor

Restrict the crossings to the image, change carriers via the marking
comparison, and lift them to the original category. The same comparison
reflects the three conditions on the marking.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeHalfBraiding RelativeCenter TwoCategory.Gray
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {J : B ⥤ C} {K : B ⥤ D}
    {F : C ⥤ D} [F.Monoidal] [F.Faithful] {i : J ⋙ F ≅ K}
    {b : ∀ W, HalfBraiding (J.obj W)} {c : ∀ W, HalfBraiding (K.obj W)}

/-- Lift a prescribed family of crossings on the image objects. -/
theorem PreservesHalfBraiding.exists_pull [F.Full] (i : J ⋙ F ≅ K)
    (c : ∀ W, HalfBraiding (K.obj W)) :
    ∃ b : ∀ W, HalfBraiding (J.obj W), PreservesHalfBraiding F i b c := by
  let Z (W : B) := (restrict F).obj ⟨K.obj W,c W⟩
  let V (W : B) : RelativeCenter F :=
    retractObj (𝟙 (Z W)) (i.hom.app W) (i.inv.app W) (i.hom_inv_id_app W) (i.inv_hom_id_app W)
  let b (W : B) : RelativeHalfBraiding F (F.obj (J.obj W)) := (V W).2
  refine ⟨fun W => preimageHalfBraiding F (b W),fun W x => ?_⟩
  have h : mapCrossing F (preimageCrossing F (b W) x) = (b W).β x := by
    apply Iso.ext
    simp [mapCrossing_hom,preimageCrossing]
  change μ F _ _ ≫ F.map (preimageCrossing F (b W) x).hom ≫ _ = _
  rw [← mapCrossing_hom_assoc,h]
  exact retractCrossing_incl (𝟙 (Z W)) (i.hom.app W) (i.inv.app W)
    (i.hom_inv_id_app W) (i.inv_hom_id_app W) x

variable [MonoidalCategory B] [BraidedCategory B] [J.Monoidal] [K.Monoidal]
    [i.hom.IsMonoidal] (h : PreservesHalfBraiding F i b c) (q : IsCentralMarking K c)

include h q in
theorem PreservesHalfBraiding.reflect_marking : IsCentralMarking J b := by
  constructor
  · intro X Y f m
    have s : Square ((c X).β (F.obj m)) ((c Y).β (F.obj m)) (K.map f) (𝟙 _) := by
      rw [Square,id_tensorHom,tensorHom_id]
      exact q.natural _ _
    have a := ((h.square X m).comp s).comp
      ((h.square Y m).inv (i:=i.app Y) (j:=Iso.refl _))
    have r : Square (mapCrossing F ((b X).β m)) (mapCrossing F ((b Y).β m))
        (F.map (J.map f)) (F.map (𝟙 m)) := by
      simpa only [Iso.app_inv,Iso.refl_inv,Category.id_comp,← i.hom.naturality f,
        Category.assoc,Iso.hom_inv_id_app,Category.comp_id,F.map_id,Functor.comp_map] using a
    simpa only [Square,id_tensorHom,tensorHom_id] using r.of_map
  · intro X Y m
    let P := mapCrossing F ((b X).β m)
    let Q := mapCrossing F ((b Y).β m)
    have a : Square (crossProduct P Q)
        (mapCrossing F (crossProduct ((b X).β m) ((b Y).β m))) (μ F _ _) (𝟙 _) := by
      rw [Square,id_tensorHom,tensorHom_id]
      exact mapCrossProduct F _ _
    have t : Square (crossProduct ((c X).β (F.obj m)) ((c Y).β (F.obj m)))
        ((c (X ⊗ Y)).β (F.obj m)) (μ K X Y) (𝟙 _) := by
      rw [Square,id_tensorHom,tensorHom_id]
      exact q.tensor _ _ _
    have p := (((a.inv (i:=μIso F _ _) (j:=Iso.refl _)).comp
      ((h.square X m).product (h.square Y m))).comp t).comp
        ((h.square (X ⊗ Y) m).inv (i:=i.app _) (j:=Iso.refl _))
    have eq := NatTrans.IsMonoidal.tensor (τ:=i.hom) X Y
    rw [comp_μ,Category.assoc] at eq
    have v : Square (mapCrossing F (crossProduct ((b X).β m) ((b Y).β m)))
        (mapCrossing F ((b (X ⊗ Y)).β m)) (F.map (μ J X Y)) (F.map (𝟙 m)) := by
      simpa only [Functor.comp_obj,μIso_inv,Iso.app_inv,Iso.refl_inv,Category.id_comp,Category.assoc,
        ← reassoc_of% eq,δ_μ_assoc,Iso.hom_inv_id_app,Category.comp_id,F.map_id] using p
    simpa only [Square,id_tensorHom,tensorHom_id] using v.of_map
  · intro X Y
    have hY : Square ((c X).β (F.obj (J.obj Y))) ((c X).β (K.obj Y))
        (𝟙 _) (i.hom.app Y) := by
      rw [Square,id_tensorHom,tensorHom_id]
      exact (c X).naturality _
    have a : Square (mapCrossing F ((b X).β (J.obj Y))) ((c X).β (K.obj Y))
        (i.hom.app X) (i.hom.app Y) := by
      simpa only [Category.comp_id,Category.id_comp,Functor.comp_obj] using
        (h.square X (J.obj Y)).comp hY
    have eq : mapCrossing K (β_ X Y) = (c X).β (K.obj Y) := by
      apply Iso.ext
      rw [mapCrossing_hom,← Category.assoc,q.braided,Category.assoc,μ_δ,Category.comp_id]
    have s := Square.mapCrossing_naturality i (β_ X Y)
    rw [eq,mapCrossing_comp] at s
    have u := (s.inv (i:=i.app X) (j:=i.app Y)).unique (a.inv (i:=i.app X) (j:=i.app Y))
    have v := congrArg Iso.hom u
    rw [mapCrossing_hom,mapCrossing_hom F] at v
    have w := F.map_injective ((cancel_mono _).mp ((cancel_epi _).mp v))
    rw [mapCrossing_hom] at w
    rw [← w,Category.assoc,Category.assoc,δ_μ,Category.comp_id]

end CatLib

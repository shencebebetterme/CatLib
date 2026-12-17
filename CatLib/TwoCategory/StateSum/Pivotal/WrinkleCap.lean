/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:52:30 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WrinkleSlide

/-! # Sliding the wrinkle through the evaluation

The dual formula to coevaluation transport, with `z` on the
right-hand factor of the source of the evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] {X D Y : B}

namespace Decorated

theorem source_ext (f : X ⟶ Y) (z w : 𝟙 X ⟶ 𝟙 X)
    (h : mk (sourceAction z f) = mk (sourceAction w f)) : sourceAction z f = sourceAction w f := by
  obtain ⟨i, hi⟩ := Quotient.exact (s := decorationSetoid X Y) (a := ⟨f,sourceAction z f⟩)
    (b := ⟨f,sourceAction w f⟩) h
  change f ≅ f at i
  exact (cancel_mono i.hom).mp (hi.trans (sourceAction_naturality w i.hom).symm)

theorem source_map {C : Type*} [Bicategory C] (F : B ⥤ᵖ C)
    {A : C} (f : F.obj Y ⟶ A) (z : 𝟙 Y ⟶ 𝟙 Y) :
    mk (sourceAction (mapRegion F z) f) = push F (mk z) ⋆ᵈ plain f := by
  have e : push F (mk z) = mk (mapRegion F z) :=
    eq_of_iso (F.mapId Y) (by simp [mapRegion])
  rw [e, plain, seq_mk, whiskerLeft_id, Category.comp_id]
  exact eq_of_iso (λ_ f).symm (by simp [sourceAction])

variable [Strict B] (G : MonoidStructure B)
local notation "I" => G.unit
variable {Z W : B}

theorem rr (a : Decorated X Y) (Z W : B) :
    right G (right G a Z) W ⋆ᵈ plain (G.α Y Z W) =
      plain (G.α X Z W) ⋆ᵈ right G a (G.obj Z W) := by
  have e : tensor G (plain (𝟙 Z)) (plain (𝟙 W)) = plain (𝟙 (G.obj Z W)) := by
    change left G Z (plain (𝟙 W)) = _
    rw [left_plain]; exact congrArg plain (G.map_id_id Z W)
  unfold right
  rw [← e]
  exact Quotient.inductionOn a (fun s => transport G.assoc (X := ((X,Z),W)) (Y := ((Y,Z),W))
    (pair (pair (Quotient.mk _ s) (plain (𝟙 Z))) (plain (𝟙 W))))

theorem rl (X : B) (a : Decorated Y Z) (W : B) :
    right G (left G X a) W ⋆ᵈ plain (G.α X Z W) =
      plain (G.α X Y W) ⋆ᵈ left G X (right G a W) :=
  Quotient.inductionOn a (fun s => transport G.assoc (X := ((X,Y),W)) (Y := ((X,Z),W))
    (pair (pair (plain (𝟙 X)) (Quotient.mk _ s)) (plain (𝟙 W))))

theorem right_unitor (t : Decorated X Y) :
    right G t I ⋆ᵈ plain (eqToHom (G.right_obj Y)) =
      plain (eqToHom (G.right_obj X)) ⋆ᵈ t := by
  rw [right_eq]
  exact Quotient.inductionOn t (fun a => transport G.right (Quotient.mk _ a))

variable {G}

theorem straightCap (d : G.DualPair D X) (t : Decorated (G.obj Y X) I) :
    right G (plain (eqToHom (G.right_obj Y).symm ≫ G.L Y d.coev ≫
      eqToHom (G.assoc_obj Y X D).symm) ⋆ᵈ right G t D ⋆ᵈ plain (eqToHom (G.left_obj D))) X
      ⋆ᵈ plain d.ev = t := by
  let a := eqToHom (G.right_obj Y).symm ≫ G.L Y d.coev ≫ eqToHom (G.assoc_obj Y X D).symm
  have key : G.R (eqToHom (G.left_obj D)) X ≫ d.ev =
      G.α I D X ≫ G.L I d.ev ≫ eqToHom (G.right_obj I) := by
    change _ = G.α I D X ≫ G.L I d.ev ≫ eqToHom (G.left_obj I)
    rw [G.map_left, ← Category.assoc, MonoidStructure.α, eqToHom_trans, G.R_eq]
  have endKey : G.R a X ≫ G.α (G.obj Y X) D X ≫ G.L (G.obj Y X) d.ev ≫
      eqToHom (G.right_obj (G.obj Y X)) = G.L Y (G.zag d.ev d.coev) := by
    simp only [a, MonoidStructure.zag, G.R_comp, G.R_eq, G.L_comp, G.L_eq, Category.assoc]
    erw [reassoc_of% (transport_left (G.RL Y d.coev X) _)]
    simp only [MonoidStructure.α, eqToHom_trans_assoc]
    erw [reassoc_of% (transport_left (G.LL Y X d.ev) _)]
    simp only [eqToHom_trans]
  have ez : plain (G.L Y (G.zag d.ev d.coev)) = plain (𝟙 (G.obj Y X)) :=
    plain_iso ((leftTensor G Y).map₂Iso d.zagIso.symm ≪≫ (leftTensor G Y).mapId X)
  rw [right_seq,right_seq,right_plain,right_plain,assoc,assoc,seq_plain,key]
  rw [← seq_plain,← seq_plain (G.L _ _),← assoc (right G (right G t D) X),rr,assoc,
    ← left_plain,← assoc (right G t _),exchange,left_plain,assoc,right_unitor]
  rw [← assoc,← assoc,← assoc,seq_plain,seq_plain,seq_plain]
  simp only [Category.assoc]
  rw [endKey,ez,left_id]

end Decorated
open Decorated

variable [Strict B] {G : MonoidStructure B}

/-- The same wrinkle dual moves `z` through the cap. -/
theorem wrinkle_cap (d : G.DualPair D X) (z : 𝟙 X ⟶ 𝟙 X) :
    sourceAction (mapRegion (leftTensor G D) z) d.ev =
      sourceAction (mapRegion (rightTensor G X) (wrinkle d z)) d.ev := by
  apply source_ext
  erw [source_map (leftTensor G D) d.ev z, source_map (rightTensor G X) d.ev (wrinkle d z),
    ← left_eq, ← right_eq]
  suffices h : mk (wrinkle d z) =
      plain (eqToHom (G.right_obj D).symm ≫ G.L D d.coev ≫ eqToHom (G.assoc_obj D X D).symm)
      ⋆ᵈ right G (left G D (mk z) ⋆ᵈ plain d.ev) D ⋆ᵈ plain (eqToHom (G.left_obj D)) by
    rw [h]
    exact (straightCap d (left G D (mk z) ⋆ᵈ plain d.ev)).symm
  erw [wrinkle_eq, target_map (rightTensor G D) d.coev z, ← right_eq, left_seq, left_plain,
    right_seq, right_plain]
  have t := rl G D (mk z) D
  have s : left G D (right G (mk z) D) ⋆ᵈ plain (eqToHom (G.assoc_obj D X D).symm) =
      plain (eqToHom (G.assoc_obj D X D).symm) ⋆ᵈ right G (left G D (mk z)) D := by
    have w := congrArg (fun v => plain (eqToHom (G.assoc_obj D X D).symm) ⋆ᵈ v ⋆ᵈ
      plain (eqToHom (G.assoc_obj D X D).symm)) t
    unfold MonoidStructure.α at w
    rw [assoc, seq_plain, eqToHom_trans, eqToHom_refl, right_id,
      assoc (plain (eqToHom (G.assoc_obj D X D))), ← assoc, seq_plain, eqToHom_trans,
      eqToHom_refl, left_id] at w
    exact w.symm
  simp only [← seq_plain, Decorated.assoc]
  rw [← Decorated.assoc (left G D (right G (mk z) D)), s, Decorated.assoc]

end CatLib.TwoCategory.StateSum

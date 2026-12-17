/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:52:02 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Wrinkle
public import CatLib.TwoCategory.StateSum.Pivotal.WrinkleStrand

/-! # Sliding the wrinkle through the coevaluation

Douglas–Reutter, proof of Proposition 2.2.9. A coupon on the identity
strand acts centrally. Consequently the sliding identity is independent
of the choice of cusps and follows from the two triangle isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {X D Y : B}

namespace Decorated

/-- The target action of an identity coupon is determined by its
isomorphism class, since it commutes with every change of strand. -/
theorem target_ext (f : X ⟶ Y) (z w : 𝟙 Y ⟶ 𝟙 Y)
    (h : mk (targetAction f z) = mk (targetAction f w)) : targetAction f z = targetAction f w := by
  obtain ⟨i, hi⟩ := Quotient.exact (s := decorationSetoid X Y) (a := ⟨f,targetAction f z⟩)
    (b := ⟨f,targetAction f w⟩) h
  change f ≅ f at i
  exact (cancel_mono i.hom).mp (hi.trans (targetAction_naturality w i.hom).symm)

theorem target_map {C : Type*} [Bicategory C] (F : B ⥤ᵖ C)
    {A : C} (f : A ⟶ F.obj Y) (z : 𝟙 Y ⟶ 𝟙 Y) :
    mk (targetAction f (mapRegion F z)) = plain f ⋆ᵈ push F (mk z) := by
  have e : push F (mk z) = mk (mapRegion F z) :=
    eq_of_iso (F.mapId Y) (by simp [mapRegion])
  rw [e, plain, seq_mk, id_whiskerRight, Category.id_comp]
  exact eq_of_iso (ρ_ f).symm (by simp [targetAction])

variable [Strict B] {G : MonoidStructure B}
local notation "I" => G.unit

/-- Straighten the zigzag on a decorated strand. The interchange
in the middle is applied to the entire endomorphism of `t`. -/
theorem straight (d : G.DualPair X D) (t : Decorated I (G.obj D Y)) :
    plain d.coev ⋆ᵈ left G D (plain (eqToHom (G.right_obj X).symm) ⋆ᵈ left G X t ⋆ᵈ
        plain (eqToHom (G.assoc_obj X D Y).symm ≫ G.R d.ev Y ≫ eqToHom (G.left_obj Y))) = t := by
  let c := eqToHom (G.left_obj I).symm
  let b := G.α D X (G.obj D Y) ≫ eqToHom (congrArg (G.obj D) (G.assoc_obj X D Y).symm) ≫
    G.L D (G.R d.ev Y) ≫ eqToHom (congrArg (G.obj D) (G.left_obj Y))
  have key : d.coev ≫ eqToHom (congrArg (G.obj D) (G.right_obj X).symm) =
      c ≫ G.R d.coev I ≫ G.α D X I := by
    rw [← Category.assoc]
    change _ = (eqToHom (G.right_obj I).symm ≫ G.R d.coev I) ≫ _
    rw [← right_inv, Category.assoc, MonoidStructure.α, eqToHom_trans]
  have endKey : eqToHom (G.left_obj (G.obj D Y)).symm ≫ G.R d.coev (G.obj D Y) ≫ b =
      G.R (G.zag d.ev d.coev) Y := by
    simp only [b, MonoidStructure.zag, G.R_comp, G.R_eq]
    rw [reassoc_of% (transport_left (G.RR d.coev D Y) (G.left_obj (G.obj D Y)).symm)]
    simp only [MonoidStructure.α, eqToHom_trans_assoc]
    rw [reassoc_of% (transport_left (G.RL D d.ev Y) _)]
    simp only [eqToHom_trans]
  have ez : plain (G.R (G.zag d.ev d.coev) Y) = plain (𝟙 (G.obj D Y)) :=
    plain_iso ((rightTensor G Y).map₂Iso d.zagIso.symm ≪≫ (rightTensor G Y).mapId D)
  rw [left_seq,left_seq,left_plain,left_plain, G.L_eq,← assoc,seq_plain,key]
  rw [← seq_plain,← seq_plain,assoc,assoc,← assoc (plain (G.α _ _ _)),← ll,assoc]
  have eb : G.α D X (G.obj D Y) ≫ G.L D (eqToHom (G.assoc_obj X D Y).symm ≫
      G.R d.ev Y ≫ eqToHom (G.left_obj Y)) = b := by
    simp only [b, G.L_comp, G.L_eq]
  rw [seq_plain,eb,← right_plain,← assoc _ (left G _ t),exchange,right_plain]
  rw [assoc,← assoc,Decorated.left_inv,assoc,seq_plain,seq_plain,endKey,ez,right_id]

end Decorated
open Decorated

variable [Strict B] {G : MonoidStructure B}

theorem Decorated.wrinkle_eq (d : G.DualPair D X) (z : 𝟙 X ⟶ 𝟙 X) :
    mk (wrinkle d z) =
      plain (eqToHom (G.right_obj D).symm) ⋆ᵈ
        left G D (mk (targetAction d.coev (mapRegion (rightTensor G D) z))) ⋆ᵈ
        plain (eqToHom (G.assoc_obj D X D).symm ≫ G.R d.ev D ≫ eqToHom (G.left_obj D)) := by
  let u := targetAction d.coev (mapRegion (rightTensor G D) z)
  have h : mk (wrinkle d z) = mk ((unfoldBend d D).map u) :=
    eq_of_iso d.zigIso.symm (by
      change (d.zigIso.inv ≫ (unfoldBend d D).map u ≫ d.zigIso.hom) ≫ d.zigIso.inv = _
      simp)
  have w : mk ((unfoldBend d D).map u) =
      plain (eqToHom (G.right_obj D).symm) ⋆ᵈ left G D (mk u) ⋆ᵈ
        plain (eqToHom (G.assoc_obj D X D).symm ≫ G.R d.ev D ≫ eqToHom (G.left_obj D)) := by
    erw [left_eq, push_mk, plain, plain, seq_mk]
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl
  exact h.trans w

/-- Move an arbitrary coupon `z` through the cup by replacing it with
the wrinkle dual on the opposite region. -/
theorem wrinkle_slide (d : G.DualPair D X) (z : 𝟙 X ⟶ 𝟙 X) :
    targetAction d.coev (mapRegion (leftTensor G X) (wrinkle d z)) =
      targetAction d.coev (mapRegion (rightTensor G D) z) := by
  apply target_ext
  erw [target_map (leftTensor G X) d.coev (wrinkle d z), wrinkle_eq, ← left_eq]
  exact straight d (mk (targetAction d.coev (mapRegion (rightTensor G D) z)))

end CatLib.TwoCategory.StateSum

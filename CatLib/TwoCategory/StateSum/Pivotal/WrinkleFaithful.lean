/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:55:35 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WrinkleCap

/-! # Recovering the identity coupon from a bend

The operation `z ↦ targetAction coev (mapRegion (leftTensor G X) z)`
is faithful on coupons. This only needs the two cusp isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {A C D X : B}

/-- Equal source actions on `f` give equal target actions on its right
adjoint, or on any isomorphic strand. -/
theorem targetAction_of_sourceAction {f : A ⟶ C} {g g' : C ⟶ A}
    (d : Bicategory.Adjunction f g) (i : g ≅ g') (z w : 𝟙 A ⟶ 𝟙 A)
    (h : sourceAction z f = sourceAction w f) : targetAction g' z = targetAction g' w := by
  apply (cancel_epi i.hom).mp
  rw [← targetAction_naturality, ← targetAction_naturality]
  apply (cancel_mono i.hom).mpr
  apply (cancel_mono (λ_ g).inv).mp
  apply d.homEquiv₂.symm.injective
  simp only [Bicategory.Adjunction.homEquiv₂_symm_apply, comp_whiskerRight,
    targetAction_whiskerRight, h]

variable [Strict B] {G : MonoidStructure B}
namespace Decorated

theorem ll_inv (G : MonoidStructure B) (D X : B) (t : Decorated D D) :
    left G D (left G X t) ⋆ᵈ plain (eqToHom (G.assoc_obj D X D).symm) =
      plain (eqToHom (G.assoc_obj D X D).symm) ⋆ᵈ left G (G.obj D X) t := by
  have w := congrArg (fun v => plain (eqToHom (G.assoc_obj D X D).symm) ⋆ᵈ v ⋆ᵈ
      plain (eqToHom (G.assoc_obj D X D).symm)) (ll G D X t)
  unfold MonoidStructure.α at w
  rw [assoc, seq_plain, eqToHom_trans, eqToHom_refl, right_id,
    assoc (plain (eqToHom (G.assoc_obj D X D))), ← assoc, seq_plain, eqToHom_trans,
    eqToHom_refl, left_id] at w
  exact w.symm

theorem left_unitor (G : MonoidStructure B) (t : Decorated A C) :
    left G G.unit t ⋆ᵈ plain (eqToHom (G.left_obj C)) =
      plain (eqToHom (G.left_obj A)) ⋆ᵈ t := by
  rw [left_eq]
  exact Quotient.inductionOn t (fun a => transport G.left (Quotient.mk _ a))

/-- Straightening the bent strand `t` with the other cusp recovers `t`. -/
theorem straighten (d : G.DualPair D X) (t : Decorated D D) :
    plain (eqToHom (G.right_obj D).symm) ⋆ᵈ
      left G D (plain d.coev ⋆ᵈ left G X t) ⋆ᵈ
      plain (eqToHom (G.assoc_obj D X D).symm ≫ G.R d.ev D ≫ eqToHom (G.left_obj D)) = t := by
  rw [left_seq, left_plain, ← seq_plain _ (_ ≫ _), ← seq_plain (G.R _ _),
    assoc (plain (G.L _ _)), ← assoc (left G D _), ll_inv, assoc (plain (eqToHom _)),
    ← right_plain, ← assoc (left G (G.obj D X) _), ← exchange, right_plain,
    assoc (plain (G.R _ _)), left_unitor]
  have e := plain_iso d.zigIso
  change plain (eqToHom _ ≫ G.L _ _ ≫ eqToHom _ ≫ G.R _ _ ≫ eqToHom _) = _ at e
  simp only [← seq_plain] at e
  simpa only [assoc, left_id] using congrArg (fun a => a ⋆ᵈ t) e

end Decorated

open Decorated

/-- If the two coupons agree on a cup, they differ by precisely the wrinkle dual. -/
theorem wrinkle_of_slide (d : G.DualPair D X) (z : 𝟙 X ⟶ 𝟙 X) (w : 𝟙 D ⟶ 𝟙 D)
    (h : targetAction d.coev (mapRegion (leftTensor G X) w) =
      targetAction d.coev (mapRegion (rightTensor G D) z)) :
    w = wrinkle d z := by
  have e : mk (wrinkle d z) = mk w := by
    rw [wrinkle_eq, ← h]
    erw [target_map (leftTensor G X) d.coev w, ← left_eq]
    exact straighten d (mk w)
  apply (show targetAction (𝟙 D) w = targetAction (𝟙 D) (wrinkle d z) → _ from by simp)
  apply target_ext
  simpa using e.symm

end CatLib.TwoCategory.StateSum

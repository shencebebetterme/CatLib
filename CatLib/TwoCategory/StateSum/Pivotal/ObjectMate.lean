/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:52:10 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMateSlide

/-! # Naturality of cap rotation

In a Gray monoid a right dual pair can bend a strand into a cap, then
straighten it naturally on arbitrary 2-cells. This gives the first
trace equality in Douglas–Reutter, Proposition 2.2.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X A Y D : B}
namespace Mate

theorem L_L_inv {C : Type*} [Category* C] (G : MonoidStructure B)
    (X A : B) {Y Z : B} (F : C ⥤ (Y ⟶ Z)) :
    L G X (L G A F) =
      pre (eqToHom (G.assoc_obj X A Y).symm)
        (post (L G (G.obj X A) F) (G.α X A Z)) := by
  rw [← L_L, pre_pre, MonoidStructure.α, eqToHom_trans, eqToHom_refl, pre_id]
  rfl

def capStart (d : G.DualPair X A) (D : B) :=
  G.L X (eqToHom (G.left_obj D).symm ≫ G.R d.coev D ≫ G.α A X D) ≫
    eqToHom (G.assoc_obj X A (G.obj X D)).symm

theorem suffix (d : G.DualPair X A) :
    G.α X A G.unit ≫ G.L X (eqToHom (G.right_obj A)) ≫ d.ev =
      G.R d.ev G.unit ≫ eqToHom (G.left_obj G.unit) := by
  rw [← Category.assoc, G.L_eq, MonoidStructure.α, eqToHom_trans]
  exact (G.map_right d.ev).symm

theorem straighten (d : G.DualPair X A) (D : B) :
    capStart d D ≫ G.R d.ev (G.obj X D) ≫ eqToHom (G.left_obj (G.obj X D)) =
      G.R (G.zig d.ev d.coev) D := by
  simp only [capStart, MonoidStructure.zig, MonoidStructure.α, G.L_comp, G.L_eq,
    G.R_comp, G.R_eq, Category.assoc]
  rw [reassoc_of% (transport_left (G.RL X d.coev D) _)]
  simp only [eqToHom_trans_assoc]
  rw [reassoc_of% (transport_left (G.RR d.ev X D) _)]
  simp only [eqToHom_trans]

def cancel (d : G.DualPair X A) (D : B) :
    pre (G.R (G.zig d.ev d.coev) D) (𝟭 (G.obj X D ⟶ G.unit)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun f =>
    (whiskerRightIso ((rightTensor G D).map₂Iso d.zigIso ≪≫
      (rightTensor G D).mapId X) f) ≪≫ λ_ f) (by
    intro f g u
    let i : G.R (G.zig d.ev d.coev) D ≅ 𝟙 (G.obj X D) :=
      (rightTensor G D).map₂Iso d.zigIso ≪≫ (rightTensor G D).mapId X
    change _ ◁ u ≫ i.hom ▷ g ≫ (λ_ g).hom = (i.hom ▷ f ≫ (λ_ f).hom) ≫ u
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc])

def step (d : G.DualPair X A) (D : B) :
    uncap d D ⋙ cap d D ≅
      pre (capStart d D) (post (pre (G.R d.ev (G.obj X D))
        (L G G.unit (𝟭 (G.obj X D ⟶ G.unit)))) (eqToHom (G.left_obj G.unit))) := by
  let F := 𝟭 (G.obj X D ⟶ G.unit)
  refine eqToIso ?_ ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerRight (exchange G d.ev F)
    (postcomp _ (eqToHom (G.left_obj G.unit)))) (precomp _ (capStart d D))
  change post (L G X (pre (eqToHom (G.left_obj D).symm ≫ G.R d.coev D ≫ G.α A X D)
    (post (L G A F) (eqToHom (G.right_obj A))))) d.ev =
      pre (capStart d D) (post (post (L G (G.obj X A) F) (G.R d.ev G.unit))
        (eqToHom (G.left_obj G.unit)))
  rw [L_pre, L_post, L_L_inv, post_pre, post_pre, post_pre, pre_pre, post_post, post_post,
    post_post, suffix]
  rfl

end Mate

/-- The right cap straightens a bent path, naturally in its coupon. -/
def uncap_cap (d : G.DualPair X A) (D : B) : uncap d D ⋙ cap d D ≅ 𝟭 _ := by
  refine Mate.step d D ≪≫ eqToIso ?_ ≪≫ Mate.cancel d D
  rw [Mate.post_pre, Mate.L_unit, Mate.pre_pre, Mate.pre_pre, Category.assoc,
    Mate.straighten]

/-- The isomorphism `(X ⊗ f#) ≫ eX ≅ (f ⊗ D) ≫ eY` is natural in `f`. -/
def objectMate_ev (d : G.DualPair X A) (e : G.DualPair Y D) :
    objectMate d e ⋙ cap d D ≅ (rightTensor G D).mapFunctor X Y ⋙ postcomp _ e.ev :=
  Functor.isoWhiskerLeft ((rightTensor G D).mapFunctor X Y ⋙ postcomp _ e.ev) (uncap_cap d D)

/-- Sliding a coupon through the target cap preserves its right planar trace. -/
theorem Planar.right_objectMate (P : Planar B) (d : G.DualPair X A) (e : G.DualPair Y D)
    {f : X ⟶ Y} (u : f ⟶ f) :
    (P.dual (G.R f D ≫ e.ev)).right ((rightTensor G D).map₂ u ▷ e.ev) =
      (P.dual (G.L X ((objectMate d e).obj f) ≫ d.ev)).right
        ((leftTensor G X).map₂ ((objectMate d e).map u) ▷ d.ev) := by
  let F := objectMate d e ⋙ cap d D
  let H := (rightTensor G D).mapFunctor X Y ⋙ postcomp _ e.ev
  let i : F ≅ H := objectMate_ev d e
  change (P.dual (H.obj f)).right (H.map u) = (P.dual (F.obj f)).right (F.map u)
  have h := P.cyclic_right (i.inv.app f) (F.map u ≫ i.hom.app f)
  rw [i.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp,
    ← i.hom.naturality, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h
  exact h

end CatLib.TwoCategory.StateSum

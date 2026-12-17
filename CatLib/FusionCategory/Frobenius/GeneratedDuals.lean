/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:06:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeneratedCrossings

/-! # Choosing actual duals of polarized boundaries -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

namespace Operator
variable {r} {A : Operator r X} {B : Operator r Y} {F : Operator r Z} {G : Operator r D}

variable {a : ExactPairing X Y}

theorem Pair.change_left (h : Pair A B a) (e : Z ≅ X) :
    Pair (A.change e) B (@exactPairingCongrLeft C _ _ Z X Y a e) :=
  ⟨h.1.comp ((change_good A e).2.whiskerRight B),
    ((change_good A e).1.whiskerLeft B).comp h.2⟩

theorem Pair.change_right (h : Pair A B a) (e : Z ≅ Y) :
    Pair A (B.change e) (@exactPairingCongrRight C _ _ X Z Y a e) :=
  ⟨h.1.comp ((change_good B e).2.whiskerLeft A),
    ((change_good B e).1.whiskerRight A).comp h.2⟩

open scoped MonoidalCategory in
theorem Pair.tensor {b : ExactPairing Z D} (h : Pair A B a) (l : Pair F G b) :
    Pair (A.pair F) (G.pair B) (@ExactPairing.tensor C _ _ X Z Y D a b) := by
  constructor
  · have t := h.1.comp (((Operator.right A).2.whiskerRight B).comp
      (((l.1.whiskerLeft A).whiskerRight B).comp
        (((assoc A F G).2.whiskerRight B).comp (assoc (A.pair F) G B).1)))
    convert t using 1
    change (a.coevaluation' ⊗≫ (X ◁ b.coevaluation') ▷ Y ⊗≫ 𝟙 ((X ⊗ Z) ⊗ (D ⊗ Y))) = _
    monoidal
  · have t := (assoc G B (A.pair F)).1.comp (((assoc B A F).2.whiskerLeft G).comp
      (((h.2.whiskerRight F).whiskerLeft G).comp (((Operator.left F).1.whiskerLeft G).comp l.2)))
    convert t using 1
    change (𝟙 ((D ⊗ Y) ⊗ (X ⊗ Z)) ⊗≫ D ◁ (a.evaluation' ▷ Z) ⊗≫ b.evaluation') = _
    monoidal

theorem Pair.replace (h : Pair A B a) {Z : C} (b : ExactPairing X Z) :
    Pair A (B.change (rightDualIso b a)) b := by
  let e := rightDualIso b a
  obtain ⟨he,hi⟩ := change_good B e
  constructor
  · have eq := rightDualIso_coevaluation b a
    have t := h.1.comp (hi.whiskerLeft A)
    change b.coevaluation' ≫ X ◁ e.hom = a.coevaluation' at eq
    rwa [← eq,Category.assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,Category.comp_id] at t
  · rw [← rightDualIso_evaluation b a]
    exact (he.whiskerRight A).comp h.2

theorem standard_pair (r : RibbonStructure C) (X : C) :
    Pair (positive r X) (incomingDual r X) (RightRigidCategory.rightDual X).exact :=
  ⟨cup_good r X,cap_good r X⟩

theorem backward_pair (r : RibbonStructure C) (X : C) :
    Pair (incomingDual r X) (positive r X)
      (@exactPairingCongrRight C _ _ (Xᘁ : C) X ((Xᘁ : C)ᘁ : C)
        (RightRigidCategory.rightDual (Xᘁ : C)).exact (r.toBraidingTwist.toPivotal.iso.app X)) :=
  ⟨rotation_good r X,pivotal_cap_good r X⟩

theorem Generated.incoming (r : RibbonStructure C) (X : C) : Generated (incomingDual r X) :=
  .dual (.pos X) (standard_pair r X) (backward_pair r X)

theorem Generated.partner (h : Generated A) :
    ∃ (Y : C) (B : Operator r Y) (a : ExactPairing X Y), Generated B ∧ Pair A B a := by
  induction h with
  | unit => exact ⟨_,Operator.unit r,exactPairingUnit,.unit,(right _).2,(right _).1⟩
  | pos X => exact ⟨_,_,_,incoming r X,standard_pair r X⟩
  | pair _ _ a b =>
    obtain ⟨_,_,_,h,t⟩ := a
    obtain ⟨_,_,_,l,u⟩ := b
    exact ⟨_,_,_,l.pair h,t.tensor u⟩
  | change _ e ih =>
    obtain ⟨_,_,_,h,t⟩ := ih
    exact ⟨_,_,_,h,t.change_left e⟩
  | dual h _ v _ => exact ⟨_,_,_,h,v⟩

theorem Generated.realize (h : Generated A) (a : ExactPairing X Y) :
    ∃ B : Operator r Y, Generated B ∧ Pair A B a := by
  obtain ⟨Z,F,b,t,p⟩ := h.partner
  exact ⟨_,t.change (rightDualIso a b),p.replace a⟩

end Operator

end CatLib.Frobenius.Alexander

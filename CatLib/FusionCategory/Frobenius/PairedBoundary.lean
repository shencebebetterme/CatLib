/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:08:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeneratedTwist

/-! # Both orientations of a pairing on generated objects -/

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

variable {a : ExactPairing X Y} {b : ExactPairing Y X}

theorem Pair.reverse (h : Pair A B a) (ha : Generated A) (hb : Generated B) :
    Pair B A (Orientation.reverse r a) := by
  have l := ha.both hb
  exact ⟨(h.1.comp l.2.2).comp (ha.unframe.whiskerLeft B),
    (ha.framing.whiskerRight B).comp (l.1.1.comp h.2)⟩

theorem Pair.compatible [Simple X] [Simple Y] (h : Pair A B a)
    (ha : Generated A) (hb : Generated B) (hc : Orientation.Compatible r a b) :
    Pair B A b := by
  obtain ⟨c,hc,ev,co⟩ := Orientation.Compatible.both r hc
  have hi : IsIntegral ℤ c := IsIntegral.of_pow (n := 2) (by decide) (by rw [hc]; exact isIntegral_one)
  have h' := h.reverse ha hb
  constructor
  · rw [co]
    exact h'.1.scale hi
  · rw [ev]
    exact h'.2.scale hi

theorem Pair.pivotal {D : Operator r (Xᘁ : C)}
    (h : Pair A D (RightRigidCategory.rightDual X).exact) (ha : Generated A) (hd : Generated D) :
    Good (unit r) (D.pair A) (bidualCup (r.toBraidingTwist.toPivotal.iso.app X)) ∧
    Good (A.pair D) (unit r) (pivotalCap r.toBraidingTwist.toPivotal X) := by
  have t := h.reverse ha hd
  constructor
  · have he := t.1
    change Good _ _ ((η_ X (Xᘁ) ≫ (β_ (Xᘁ : C) X).inv) ≫ (Xᘁ : C) ◁ (r.θ.app X).inv) at he
    rw [rotated_twist r,Category.assoc,← whiskerLeft_comp] at he
    change Good _ _ (rotationCup r.toBraidingTwist.toPivotal X ≫ (Xᘁ : C) ◁
      ((r.θ.app X).hom ≫ (r.θ.app X).inv)) at he
    rw [Iso.hom_inv_id,whiskerLeft_id,Category.comp_id] at he
    exact he
  · rw [cap_turn]
    exact t.2

end Operator

abbrev Boundary (r : RibbonStructure C) (X : C) := {A : Operator r X // A.Generated}

namespace Boundary
variable {r}

def partner (A : Boundary r X) (a : ExactPairing X Y) : Boundary r Y :=
  ⟨(A.property.realize a).choose,(A.property.realize a).choose_spec.1⟩

theorem pair_partner (A : Boundary r X) (a : ExactPairing X Y) :
    Operator.Pair A.val (partner A a).val a := (A.property.realize a).choose_spec.2

def pos (r : RibbonStructure C) (X : C) : Boundary r X := ⟨_,.pos X⟩

def neg (r : RibbonStructure C) (d : HasLeftDual X) : Boundary r X :=
  partner (pos r d.leftDual) d.exact

def dual (A : Boundary r X) := partner A (RightRigidCategory.rightDual X).exact

theorem paired (A : Boundary r X) :
    Operator.Pair A.val (dual A).val (RightRigidCategory.rightDual X).exact := pair_partner _ _

end Boundary

end CatLib.Frobenius.Alexander

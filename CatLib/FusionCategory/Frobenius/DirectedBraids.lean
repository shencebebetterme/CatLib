/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:09:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundaryInterpretation

/-! # Algebraic braid closure for directed ribbon diagrams

Each oriented generator acts on every open cut. On empty boundaries
this gives an iterated partial closure of framed braids.
-/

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

open Contraction
variable (d : ∀ X : C, HasLeftDual X)

variable {A B : Shape C} {x : Orient A} {y : Orient B} {f : A.eval ⟶ B.eval}

theorem chosen {a : ExactPairing X Y} (ha : d Y = @HasLeftDual.mk C _ _ Y X a) :
    Operator.Pair (Boundary.pos r X).val (Boundary.neg r (d Y)).val a := by
  rw [ha]
  exact Boundary.pair_partner (Boundary.pos r X) a

theorem valid_change (h : Turns r d A B f x y) : Valid r d A B f x y := by
  induction h with
  | move e => exact (valid_move r d e).1
  | @cup X Y _ _ a b ha hb h x =>
    cases x
    · exact (chosen r d ha).1
    · exact ((chosen r d hb).compatible (Boundary.pos r Y).property
        (Boundary.neg r (d X)).property (Orientation.Compatible.symm r h)).1
  | @cap X Y _ _ a b ha hb h x =>
    cases x
    · exact ((chosen r d ha).compatible (Boundary.pos r X).property
        (Boundary.neg r (d Y)).property h).2
    · exact (chosen r d hb).2

theorem valid (h : Directed r.toBraidingTwist.toPivotal (Turns r d) A B f x y) :
    Valid r d A B f x y := by
  induction h with
  | move e => exact (valid_move r d e).1
  | change e => exact valid_change r d e
  | cup A x => exact (valid_pair r d A x).1
  | cap A x => exact (valid_partner r d A x).2
  | turn A x =>
    exact ((valid_partner r d A x).pivotal (interpret r d A ((signs A).flip x)).property
      (interpret r d A.dual x).property).1
  | close A x =>
    exact ((valid_pair r d A x).pivotal (interpret r d A x).property
      (interpret r d A.dual ((signs A).flip x)).property).2
  | comp _ _ h l => exact h.comp l
  | tensor _ _ h l => exact h.tensor l

theorem directed_closure : DirectedClosure r := by
  intro d f hf
  exact Operator.Good.empty (valid r d hf)

theorem links_of_characters {R : ExtraArrows C} (hc : HighUnitBraidCharacters ℂ C)
    (hd : Admits R (Turns r d)) : IntegralLinks ℂ r.toBraidingTwist.toPivotal R :=
  integral_links r (directed_closure r) hc d hd

end CatLib.Frobenius.Alexander

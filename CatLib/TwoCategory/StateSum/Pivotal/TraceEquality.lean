/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:59:57 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.CircularWrinkle
public import CatLib.TwoCategory.StateSum.Pivotal.ReverseCap
public import CatLib.TwoCategory.StateSum.Pivotal.Automatic

/-! # Douglas–Reutter, Proposition 2.2.9

For a coupon `u : f ⟶ f` the back cut at `eY` equals the source cut
at `iX#`. The computation takes place in `End(𝟙 I)` for any strict
Gray monoid. No field, finiteness, sphericality or circularity is used.

The back equality uses only cancellation of the two open twists and
the comparison of the positive evaluation with the opposite cup.
The front equality is obtained by applying the back equality to `f#`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {S : Surface G} {X Y : B} {f : X ⟶ Y}

/-- Move a cut on the cap to the source region. The planar trace
of the coupon is computed before the fold is closed. -/
theorem TwistCancellation.backCap_left (h : S.TwistCancellation) (u : f ⟶ f) :
    S.backCap u = S.backCap ((S.planar.dual f).left u) := by
  rw [S.backCap_sharp u, h.right u, S.backCap_turnRegion]

/-- Proposition 2.2.9 with local fold data at the source and the
open cancellation form of the ribbon condition. -/
theorem TwistCancellation.back (h : S.TwistCancellation)
    (i : (S.planar.dual (S.positive X).ev).star ≅ (S.negative X).coev)
    (u : f ⟶ f) : S.backCap u = S.back u := by
  rw [h.backCap_left u, S.back_left u, S.backCap_transfer]
  exact (S.compatible.close_eq_transfer (S.right _) i _).symm

variable (t : S.Ribbon) (z : S.BentTriangles) (d : S.FoldAdjoints)
    (w : S.InvolutiveFolds)

include t z d in
/-- Douglas–Reutter 2.2.9. In the notation of the paper,
`trR(eY ∘ (u ⊗ Y#)) = trL((u ⊗ X#) ∘ iX#)`. -/
theorem Ribbon.back_eq (u : f ⟶ f) : S.backCap u = S.back u :=
  TwistCancellation.back (t.cancel z) (d.positive X) u

include t z d w in
/-- The opposite orientation, obtained by applying the back equation
to the dual objects and using both circular wrinkle equations. -/
theorem Ribbon.front_eq (u : f ⟶ f) : S.frontCap u = S.front u := by
  let v := (S.sharp X Y).map u
  have left : (S.planar.dual ((S.sharp X Y).obj f)).left v =
      wrinkle (S.negative Y) ((S.planar.dual f).right u) :=
    (t.left z u).trans (d.wrinkle_compare _)
  rw [S.cap_iterated u, w.frontCap_wrinkle, ← left, t.back_eq z d,
    ← S.back_left v, ← t.back_eq z d v, S.backCap_iterated v]
  rw [t.circular_wrinkle z d u, ← w.frontCap_wrinkle,
    ← d.front_eq, ← S.front_left u]

/-- The two independent cuts of each oriented sphere agree. -/
theorem Ribbon.circular (t : S.Ribbon) (z : S.BentTriangles)
    (d : S.FoldAdjoints) (w : S.InvolutiveFolds) : S.Circular where
  front_eq u := (t.front_eq z d w u).symm
  back_eq u := (t.back_eq z d u).symm

/-- Construct the input of the automatic sphericality theorem.
The circular cut identities are now derived from the open equations. -/
def Ribbon.traceData (t : S.Ribbon) (z : S.BentTriangles)
    (d : S.FoldAdjoints) (w : S.InvolutiveFolds) (n : S.Nested) : S.PivotalTraceData :=
  ⟨t.circular z d w, d, n⟩

end CatLib.TwoCategory.StateSum.Surface

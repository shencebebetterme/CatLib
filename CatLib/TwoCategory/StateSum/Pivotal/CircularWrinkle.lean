/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:59:55 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.BentAdjunction
public import CatLib.TwoCategory.StateSum.Pivotal.MateProductLeft
public import CatLib.TwoCategory.StateSum.Pivotal.MateProductRight
public import CatLib.TwoCategory.StateSum.Pivotal.WrinkleCompare

/-! # The circular wrinkle equation

Douglas–Reutter, proof of Proposition 2.2.9. Transporting a decorated
loop through an object bend changes which planar trace is taken.
We prove the two orientations separately. Only the final comparison
with the wrinkle on the opposite folds uses the fold adjunctions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {S : Surface G} {X Y : B} {f : X ⟶ Y}

/-- The open twist and inverse twist cancel on the adjoint of `f#`.
This formulation uses only the cup and cap obtained by bending at `X`. -/
def TwistCancellation (S : Surface G) : Prop :=
  ∀ {X Y : B} (f : X ⟶ Y),
    let b := S.planar.dual ((S.sharp X Y).obj f)
    b.over (S.cup (S.planar.dual f)) ≫ b.under (S.cap (S.planar.dual f)) = 𝟙 b.star

theorem Ribbon.cancel (t : S.Ribbon) (z : S.BentTriangles) : S.TwistCancellation :=
  fun f => (t f).cancel (z.left f)

/-- Before changing to the opposite folds, the right trace of `u#`
is the object mate of the left trace of `u`. -/
theorem TwistCancellation.right (h : S.TwistCancellation) (u : f ⟶ f) :
    (S.planar.dual ((S.sharp X Y).obj f)).right ((S.sharp X Y).map u) =
      S.turnRegion ((S.planar.dual f).left u) :=
  (S.planar.dual f).turn_trace_of_cancel (S.sharp X X) (objectMate_id (S.positive X))
    (objectMate_comp (S.positive X) (S.positive Y) (S.positive X) f (S.planar.dual f).star)
    _ (h f) u _ (objectMate_comp_left _ _ _ u _)

/-- The circular wrinkle equation `trR(u#) = trL(u)⁺`. -/
theorem Ribbon.circular_wrinkle (t : S.Ribbon) (z : S.BentTriangles) (d : S.FoldAdjoints)
    (u : f ⟶ f) :
    (S.planar.dual ((S.sharp X Y).obj f)).right ((S.sharp X Y).map u) =
      wrinkle (S.negative X) ((S.planar.dual f).left u) :=
  (TwistCancellation.right (t.cancel z) u).trans (d.wrinkle_compare _)

/-- Turn the opposite planar trace. Here the coupon in `f* ≫ f`
is on the second factor. -/
theorem Ribbon.left (t : S.Ribbon) (z : S.BentTriangles) (u : f ⟶ f) :
    (S.planar.dual ((S.sharp X Y).obj f)).left ((S.sharp X Y).map u) =
      S.turnRegion ((S.planar.dual f).right u) := by
  let a := S.planar.dual f
  let D := S.sharp Y Y
  let i := objectMate_id (S.positive Y)
  let m := objectMate_comp (S.positive Y) (S.positive X) (S.positive Y) a.star f
  have nat : D.map (a.star ◁ u) ≫ m.hom =
      m.hom ≫ (S.sharp X Y).map u ▷ (S.sharp Y X).obj a.star :=
    objectMate_comp_right (S.positive Y) (S.positive X) (S.positive Y) a.star u
  refine ((t f).left (z.right f) ((S.sharp X Y).map u)).symm.trans ?_
  change (i.inv ≫ D.map a.back.unit ≫ m.hom) ≫
    (S.sharp X Y).map u ▷ (S.sharp Y X).obj a.star ≫
    (m.inv ≫ D.map a.out.counit ≫ i.hom) = i.inv ≫ D.map (a.right u) ≫ i.hom
  simp only [Ambi.right, Functor.map_comp, Category.assoc]
  rw [← Category.assoc m.hom, ← nat, Category.assoc, Iso.hom_inv_id_assoc]

end CatLib.TwoCategory.StateSum.Surface

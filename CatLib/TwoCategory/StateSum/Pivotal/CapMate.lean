/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:56:13 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.FoldRotation
public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMate

/-! # Comparing the cap with a trace on the dual object

Douglas–Reutter, Proposition 2.2.9. Move the evaluation past the strand
and take its right trace on the dual object. For an identity strand
this also computes the effect of a wrinkle on the evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {X Y : B}

theorem Compatible.right_identity_iso {P : Planar B} (c : Compatible P)
    {t : X ⟶ X} (i : t ≅ 𝟙 X) (v : t ⟶ t) :
    (P.dual t).right v = i.inv ≫ v ≫ i.hom := by
  have h := P.cyclic_right (v ≫ i.hom) i.inv
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, (c.identity X).right,
    Ambi.identity_right] at h
  exact h

namespace Surface

variable [Strict B] {G : MonoidStructure B} (S : Surface G)

/-- The object mate on the positive folds, a functor on the hom category. -/
abbrev sharp (X Y : B) := objectMate (S.positive X) (S.positive Y)

/-- Apply the object mate and remove the two cusps at the identity. -/
def turnRegion (z : 𝟙 X ⟶ 𝟙 X) : 𝟙 (S.dual X) ⟶ 𝟙 (S.dual X) :=
  (objectMate_id (S.positive X)).inv ≫ (S.sharp X X).map z ≫
    (objectMate_id (S.positive X)).hom

/-- The first two steps in the proof. Move `eY` across `f` and then
close `f#` before closing `eX`. -/
theorem backCap_sharp {f : X ⟶ Y} (u : f ⟶ f) :
    S.backCap u = S.planar.transfer (S.positive X).ev
      (mapRegion (leftTensor G X)
        ((S.planar.dual ((S.sharp X Y).obj f)).right ((S.sharp X Y).map u))) := by
  let T := leftTensor G X
  let p := (S.sharp X Y).obj f
  let v := (S.sharp X Y).map u
  refine (S.planar.right_objectMate (S.positive X) (S.positive Y) u).trans ?_
  erw [(S.compatible.comp (T.map p) (S.positive X).ev).right, Ambi.comp_right,
    (S.left X p).right, Ambi.map_right]
  rfl

/-- Slide an identity coupon around the cap without comparing opposite
orientations or assuming the surface ribbon equation. -/
theorem backCap_turnRegion (z : 𝟙 X ⟶ 𝟙 X) :
    S.backCap z =
      S.planar.transfer (S.positive X).ev (mapRegion (leftTensor G X) (S.turnRegion z)) := by
  rw [S.backCap_sharp z,
    S.compatible.right_identity_iso (objectMate_id (S.positive X))]
  rfl

end Surface
end CatLib.TwoCategory.StateSum

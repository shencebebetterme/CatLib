/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:57:31 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.WrinkleCap
public import CatLib.TwoCategory.StateSum.Pivotal.DimensionFusion

/-! # Reversing the cap in Douglas–Reutter, Proposition 2.2.9

Transporting the evaluation comparison along object double duality
gives the comparison in the opposite order. A wrinkle then changes a
front cap at `X` to a back cap at `X#`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {S : Surface G} (d : S.InvolutiveFolds) {X : B}

/-- Transport both sheets of a negative evaluation along an object equality. -/
theorem negative_transport {Y : B} (p : X = Y) :
    (S.negative X).ev =
      eqToHom (congrArg (fun Z => G.obj (S.dual Z) Z) p) ≫ (S.negative Y).ev := by
  subst Y
  rw [eqToHom_refl, Category.id_comp]

/-- The opposite evaluation `e(X#)` agrees with the negative cap at
`X` after transporting its second argument from `X` to `X##`. -/
def InvolutiveFolds.opposite (X : B) :
    (S.negative X).ev ≅ eqToHom (congrArg (G.obj (S.dual X)) (d.twice X).symm) ≫
      (S.positive (S.dual X)).ev := by
  refine eqToIso (negative_transport (S := S) (d.twice X).symm) ≪≫
    whiskerLeftIso _ (d.evaluation (S.dual X)) ≪≫ eqToIso ?_
  rw [eqToHom_trans_assoc]

private theorem right_transport {Y Z : B} (p : Y = Z)
    (g : G.obj X Z ⟶ G.unit) (z : 𝟙 X ⟶ 𝟙 X) :
    S.planar.transfer (eqToHom (congrArg (G.obj X) p) ≫ g) (mapRegion (rightTensor G Y) z) =
      S.planar.transfer g (mapRegion (rightTensor G Z) z) := by
  subst Z
  rw [eqToHom_refl, Category.id_comp]

include d in
/-- The front trace at the cap equals the back trace of the wrinkle dual. -/
theorem InvolutiveFolds.frontCap_wrinkle (z : 𝟙 X ⟶ 𝟙 X) :
    S.frontCap z = S.backCap (wrinkle (S.negative X) z) := by
  rw [S.frontCap_transfer, S.backCap_transfer]
  refine Eq.trans ?_ ((S.planar.transfer_iso (d.opposite X)
    (mapRegion (rightTensor G X) (wrinkle (S.negative X) z))).trans
      (right_transport (S := S) (d.twice X).symm _ _))
  exact congrArg (S.planar.dual (S.negative X).ev).right (wrinkle_cap (S.negative X) z)

end CatLib.TwoCategory.StateSum.Surface

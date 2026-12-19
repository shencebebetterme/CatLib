/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:12:37 +08:00
-/
module

public import CatLib.FusionCategory.Center.ExchangeSections
public import CatLib.Models.GradedVec.Twist.PicardDouble

/-! # Exchanging the two sections in the graded model -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
open scoped Classical IsMulCommutative
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid braid
set_option maxHeartbeats 1400000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false

universe u
variable {G k : Type u} [CommGroup G] [Field k] (a : cocycles G kˣ)
local notation "L" => GradedVec.line k
local notation "T" => Vec a

/-- On pure characters, exchanging the sections inverts the character. -/
theorem exchange_character (χ : G →* kˣ) :
    Nonempty ((exchange (T)).obj (centralPair a (1,χ)).obj ≅ (centralPair a (1,χ⁻¹)).obj) := by
  let Q := centralPair a (1,χ)
  let X := Q.obj
  let Y := (exchange (T)).obj X
  apply CentralLine.iso_of_acts _ _ (Iso.refl _)
  intro y v
  let W : T := L y
  let x := (1 : G)
  let g := x*y
  have b : a.val.2 x y * a.val.2 y x = 1 := by
    have t : bilinear (form a) x y = a.val.2 x y * a.val.2 y x := by
      change polar (fun z => a.val.2 z z) x y = _
      rw [polar,diagonal_mul a.property,mul_div_cancel_left]
    rw [← t,show x = 1 from rfl,map_one]
    rfl
  apply (lineLeftFiber (L x).obj (mul_comm y x)).injective
  rw [map_smul,lineLeftFiber_apply,lineLeftFiber_apply]
  refine (centralTransport_line Y y (mul_comm x y) v).symm.trans ?_
  let i := (β_ W X.1) ≪≫ X.2.β W
  apply ((GradedVec.eval k g).mapIso i).toLinearEquiv.injective
  have e : (Y.2.β W).hom ≫ i.hom = (β_ X.1 W).hom := by
    change (((exchange (T)).obj X).2.β W).hom ≫ (β_ W X.1).hom ≫ (X.2.β W).hom = _
    rw [exchange_crossing,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  change ((Y.2.β W).hom ≫ i.hom).hom.app ⟨g⟩
    (pureTensor X.1.obj W.obj rfl v (lineVector y)) =
    (X.2.β W).hom.hom.app ⟨g⟩ ((crossing a.val.2 W.obj X.1.obj).app ⟨g⟩
      ((((χ y)⁻¹ * a.val.2 x y : kˣ) : k) • pureTensor W.obj X.1.obj (mul_comm y x) (lineVector y) v))
  rw [e,map_smul,crossing_pure,map_smul,map_smul,centralTransport_pure X W (mul_comm x y)]
  have u : centralTransport X y (mul_comm x y) v = ((χ y * a.val.2 x y : kˣ) : k) • v :=
    Q.acts y v
  rw [u,pureTensor_smul_right,smul_smul,smul_smul]
  change (crossing a.val.2 X.1.obj W.obj).app ⟨g⟩
    (pureTensor X.1.obj W.obj rfl v (lineVector y)) = _
  rw [crossing_pure,← Units.val_mul,← Units.val_mul]
  have t : (χ y)⁻¹ * a.val.2 x y * (a.val.2 y x * (χ y * a.val.2 x y)) = a.val.2 x y := by
    rw [← mul_assoc, mul_assoc (χ y)⁻¹,b,mul_one,inv_mul_cancel_left]
  rw [mul_assoc _ (a.val.2 y x),t]

end CatLib.AbelianThreeCocycle

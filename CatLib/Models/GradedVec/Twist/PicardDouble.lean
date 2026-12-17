/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:05:59 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralLabels
public import CatLib.Models.GradedVec.Twist.SplitExtension
public import CatLib.GroupTheory.PicardAction
public import CatLib.FusionCategory.Center.NondegeneratePairs

/-! # The marked quadratic double of a braided pointed category -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
open scoped Classical IsMulCommutative
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid braid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
universe u
variable {G k : Type u} [CommGroup G] [Field k] (a : cocycles G kˣ)

abbrev form := diagonal G kˣ a
abbrev assoc := Laws.pentagon a.property

/-- Give a line its braided crossing multiplied by an ordinary character. -/
def centralPair (z : G × (G →* kˣ)) : CentralLine (assoc a) :=
  ⟨z.1,fun x => z.2 x * a.val.2 z.1 x,fun _ => mul_comm _ _,by
    intro x y
    have h : Laws a.val.1 a.val.2 := a.property
    rw [mul_mul_mul_comm, map_mul]
    have e := (h.sectionHom z.1).law x y
    change a.val.2 z.1 x * a.val.2 z.1 y = doubleTheta a.val.1 z.1 x y * a.val.2 z.1 (x*y) at e
    rw [e,mul_left_comm]⟩

def centralPairEquiv : G × (G →* kˣ) ≃* CentralLine (assoc a) := by
  have h : Laws a.val.1 a.val.2 := a.property
  refine MulEquiv.mk' (Equiv.ofBijective (centralPair a) ?_) ?_
  · constructor
    · rintro ⟨x,χ⟩ ⟨y,ψ⟩ e
      obtain rfl : x = y := congrArg CentralLine.z e
      exact Prod.ext rfl (MonoidHom.ext fun z =>
        mul_right_cancel (show χ z * a.val.2 x z = ψ z * a.val.2 x z from
          congrArg (fun P => P.c z) e))
    · intro P
      let Q := h.sectionHom P.z
      let χ := MonoidHom.mk' (fun x => P.c x / Q.c x) (by
        intro x y
        rw [div_mul_div_comm,P.law,Q.law,show Q.z = P.z from rfl,mul_div_mul_left_eq_div])
      exact ⟨(P.z,χ),CentralLine.ext rfl (funext fun x => div_mul_cancel (P.c x) (Q.c x))⟩
  · rintro ⟨x,χ⟩ ⟨y,ψ⟩
    change centralPair a ((x,χ) * (y,ψ)) = centralPair a (x,χ) * centralPair a (y,ψ)
    refine CentralLine.ext (CentralLine.z_mul (centralPair a (x,χ)) (centralPair a (y,ψ))).symm (funext fun z => ?_)
    have t := congrArg (fun P => P.c z) (map_mul h.sectionHom x y)
    rw [CentralLine.c_mul] at t ⊢
    change a.val.2 (x*y) z = conjugationCochain a.val.1 z x y * (a.val.2 x z * a.val.2 y z) at t
    change χ z * ψ z * a.val.2 (x*y) z =
      conjugationCochain a.val.1 z x y * (χ z * a.val.2 x z * (ψ z * a.val.2 y z))
    rw [t,mul_mul_mul_comm (χ z) (a.val.2 x z),mul_left_comm]

theorem centralPair_form (z : G × (G →* kˣ)) :
    (centralPair a z).c (centralPair a z).z = PointedPicard.double (form a) z := rfl

theorem centralPair_pointed [Finite G] [IsAlgClosed k] [CharZero k] :
    IsPointedTensorCategory (C := Center (Vec a)) :=
  (CentralLine.pointed_iff (assoc a)).mpr ⟨inferInstance,Laws.soft a.property⟩

local notation "L" => GradedVec.line k

theorem positive_pair (x : G) :
    Nonempty ((Center.ofBraided (Vec a)).obj (L x) ≅ (centralPair a (x,1)).obj) := by
  apply CentralLine.iso_of_acts _ _ (Iso.refl _)
  intro y v
  let X := (Center.ofBraided (Vec a)).obj (L x)
  apply (lineLeftFiber (L x).obj (mul_comm y x)).injective
  rw [map_smul,lineLeftFiber_apply,lineLeftFiber_apply]
  refine (centralTransport_line X y (mul_comm x y) v).symm.trans ?_
  change (crossing a.val.2 (L x).obj (L y).obj).app ⟨x*y⟩ (pureTensor _ _ rfl v (lineVector y)) =
    ((1 * a.val.2 x y : kˣ) : k) • _
  rw [crossing_pure,one_mul]

theorem negative_pair (x : G) :
    Nonempty ((reverseBraided (A := Vec a)).obj (L x) ≅
      (centralPair a (PointedPicard.negative (form a) x)).obj) := by
  have m (y : G) : bilinear (form a) x y = a.val.2 x y * a.val.2 y x := by
    change polar (fun z => a.val.2 z z) x y = a.val.2 x y * a.val.2 y x
    rw [polar,diagonal_mul a.property,mul_div_cancel_left]
  apply CentralLine.iso_of_acts _ _ (Iso.refl _)
  intro y v
  let X := (reverseBraided (A := Vec a)).obj (L x)
  apply (lineLeftFiber (L x).obj (mul_comm y x)).injective
  rw [map_smul,lineLeftFiber_apply,lineLeftFiber_apply]
  refine (centralTransport_line X y (mul_comm x y) v).symm.trans ?_
  change (crossing (fun z w => (a.val.2 w z)⁻¹) (L x).obj (L y).obj).app ⟨x*y⟩
    (pureTensor _ _ rfl v (lineVector y)) =
    (((bilinear (form a) x y)⁻¹ * a.val.2 x y : kˣ) : k) • _
  rw [crossing_pure,m y,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

end CatLib.AbelianThreeCocycle

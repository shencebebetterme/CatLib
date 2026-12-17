/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:54:30 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DeligneTowers
public import CatLib.FusionCategory.Grading.ReverseConstituents
public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.TensorCategory.Module.DualCenterBraiding
public import CatLib.TensorCategory.Module.RegularDual

/-! # Drinfeld centers and nilpotent Morita partners

Use the regular module category to identify the center for the reverse
tensor product. Comparing the two factorizations of the double center
gives a concrete Morita partner for the center.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct MonoidalOpposite
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
    FusionCategory.reverseTensor FusionCategory.center FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C P : Type (u+1)} [Category.{u} C] [Category.{u} P] [FusionCategory k C] [FusionCategory k P]

/-- The center for the reverse tensor product has the reverse braiding. -/
def centerOfReverse (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (P : Type (u+1)) [Category.{u} P] [FusionCategory k P] :
    letI := reverseBraiding (Center P)
    LinearBraidedEquivalence k (Center Pᴹᵒᵖ) (Center P) := by
  letI := regularLinearModuleCategory k (C := P)
  let e := FusionCenter.linearMapEquivalence (k := k) (regularMoritaDualEquivalence k P).equiv.functor
  let : Simple (𝟙_ P) := RingCategory.simpleUnit k
  let f := DualModuleCategory.braidedCenterOfNonzero (C := P) k (M := P)
    ⟨𝟙_ P, Simple.not_isZero _⟩
  letI := reverseBraiding (Center P)
  exact e.trans f

/-- A Morita partner of the center is the product of any Morita partner
of the original category with its tensor reverse. -/
theorem HaveEquivalentCenters.centerProduct (h : HaveEquivalentCenters k C P) :
    HaveEquivalentCenters k (Center C) (FusionProduct k P Pᴹᵒᵖ) := by
  obtain ⟨e⟩ := h.nonempty_linearBraidedEquivalence
  let p := (Witt.center k C).centerProduct
  let q := (Witt.centerTensorProduct k P Pᴹᵒᵖ).precompose
    (X' := Witt.center k C) (Y' := (Witt.center k C).reverse) e
    (by
      let a := e.reverse
      let b := centerOfReverse k P
      letI := reverseBraiding (Center C)
      letI := reverseBraiding (Center P)
      exact a.trans b.symm)
  exact ofLinear (p.compare q)

/-- EGNO 9.8.4, closure under Drinfeld centers. -/
theorem IsWeaklyGroupTheoreticalFusion.center (h : IsWeaklyGroupTheoreticalFusion k C) :
    IsWeaklyGroupTheoreticalFusion k (Center C) := by
  obtain ⟨P,nil,h⟩ := h
  exact weaklyGroupTheoretical_of_nilpotentPartner
    (nil.deligne k (TensorConstituents.nilpotent_reverse k nil)) h.centerProduct

end CatLib

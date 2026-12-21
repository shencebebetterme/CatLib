/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:12:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.QuotientRepresentations
public import CatLib.Models.GradedVec.Twist.Dimension
public import CatLib.FusionCategory.Dimension.Join
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.BraidedSubcategoryAction

/-! # Dimension of a fusion subcategory of a twisted double -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleTriple
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center braidedFusionCenter
set_option maxHeartbeats 850000
variable {G k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "A" => (fluxTriple n (⊥ : Subgroup G)).subcategory h

theorem charge_intersection_dim (P : DoubleTriple ω) :
    ((A) ⊓ P.subcategory h).fpDim = P.H.index := by
  let := P.normalH
  let := SimpleClass.fintype k (TwistedGradedVec ω h)
  let γ := quotientLines h P.H
  let F := γ.representationFunctor
  let j := γ.representationFullyFaithful (quotientLines_faithful h P.H)
  let := FiniteGroupRepresentations.symmetricFusionStructure k (G ⧸ P.H)
  let := SimpleClass.fintype k (FDRep k (G ⧸ P.H))
  have e : (A) ⊓ P.subcategory h = FusionImage.classes k F j := by
    apply BraidedAutEquivClass.eq_of_properties
    intro X
    rw [ClosedSimpleClasses.property_inf,FusionImage.property]
    exact (intersection_image h n P X).symm
  rw [e,FusionImage.fpDim,FiniteGroupRepresentations.globalFPDim,P.H.index_eq_card]

include n in
/-- FPdim S(K,H,B) = |K| [G:H]. Intersect with the charge category
and repeat with the Müger centralizer to compute the join. -/
theorem subcategory_fpDim (P : DoubleTriple ω) :
    (P.subcategory h).fpDim = (Nat.card P.K : ℝ) * P.H.index := by
  let := SimpleClass.fintype k (TwistedGradedVec ω h)
  have self : (A).centralizer = A := by
    rw [centralizer_subcategory h n]
    congr 1
  have ambient : fusionGlobalFPDim (C := Center (TwistedGradedVec ω h)) k =
      (Nat.card G : ℝ)^2 := by
    rw [globalFPDim_center k,TwistedGradedVec.globalFPDim h,Nat.card_eq_fintype_card]
  have unit : (A).fpDim = Nat.card G := by
    have e := (A).fpDim_mul_centralizer_of_ambient_nondegenerate (isMugerNondegenerate_center k)
    rw [ambient,self,← sq] at e
    exact (sq_eq_sq₀ (A).fpDim_pos.le (by positivity)).mp e
  have join := ((A) ⊔ P.subcategory h).fpDim_mul_centralizer_of_ambient_nondegenerate
    (isMugerNondegenerate_center k)
  rw [ClosedSimpleClasses.centralizer_sup,self,P.centralizer_subcategory h n,
    charge_intersection_dim h n,ambient] at join
  change _ * (P.K.index : ℝ) = _ at join
  have d : ((A) ⊔ P.subcategory h).fpDim = (Nat.card G : ℝ) * Nat.card P.K := by
    apply mul_right_cancel₀ (show (P.K.index : ℝ) ≠ 0 by exact_mod_cast P.K.index_ne_zero_of_finite)
    rw [join,mul_assoc,← Nat.cast_mul,P.K.card_mul_index,sq]
  have t := (A).fpDim_mul_eq_sup_mul_inf (P.subcategory h)
  rw [unit,d,charge_intersection_dim h n,mul_assoc] at t
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℝ) ≠ 0) t

end CatLib.DoubleTriple

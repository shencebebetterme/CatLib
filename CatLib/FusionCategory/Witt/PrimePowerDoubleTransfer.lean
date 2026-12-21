/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:47:09 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimePowerDouble
public import CatLib.FusionCategory.Witt.LagrangianTransfer
public import CatLib.FusionCategory.Dimension.GaussTransfer

/-! # The prime-power double criterion over the ground field

For global FP dimension m², the canonical normalization of the central
charge uses the integer m. The common form compares this scalar and the
existence of a Lagrangian representation independently.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k}
    {m n p : ℕ}

/-- A Lagrangian subcategory also determines the order in a normalized
twisted double presentation. -/
theorem twistedDouble_order_iff (X : Model k) (m : ℕ) :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = m ∧ IsTwistedDouble X G) ↔
    fusionGlobalFPDim (C := X.C) k = (m : ℝ)^2 ∧ HasLagrangianRepresentation k X.C := by
  constructor
  · rintro ⟨G,g,ft,rfl,w⟩
    refine ⟨w.dimension,(lagrangianRepresentation_iff_pointedCenter k X.nd).mpr ?_⟩
    obtain ⟨ω,h,_,e⟩ := w
    exact ⟨G,g,inferInstance,ω,h,e⟩
  · rintro ⟨d,a⟩
    obtain ⟨G,g,f,ω,h,⟨e⟩⟩ := a.exists_pointedCenter k X.nd
    let := Fintype.ofFinite G
    let := PointedFusionCategory.ofExisting k (TwistedGradedVec ω h) (TwistedGradedVec.pointed ω h)
    obtain ⟨H,u,ft,α,c,norm,E,lin,⟨mon⟩,_⟩ :=
      PointedFusionCategory.exists_normalizedPresentation (C := TwistedGradedVec ω h) k
    have w : IsTwistedDouble X H :=
      ⟨α,c,norm,⟨e.trans (braidedEquivalence (k := k) E)⟩⟩
    exact ⟨H,u,ft,Nat.pow_left_injective (by decide : 2 ≠ 0)
      (by exact_mod_cast w.dimension.symm.trans d),w⟩

theorem charge_one_iff_gauss_nat {Y : Model ℂ} [Fintype (SimpleClass Y.C)]
    {s : RibbonStructure Y.C} (hs : PositiveRibbon s)
    (d : fusionGlobalFPDim (C := Y.C) ℂ = (m : ℝ)^2) :
    multiplicativeCentralCharge s = 1 ↔ positiveGaussSum ℂ s = m := by
  have nz : (m : ℂ) ≠ 0 := by
    have b := one_le_fusionGlobalFPDim ℂ Y.C
    rw [d] at b
    have h : m ≠ 0 := by rintro rfl; norm_num at b
    exact_mod_cast h
  rw [multiplicativeCentralCharge_eq s (s.isModular_iff_isMugerNondegenerate.mpr Y.nd)]
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass Y.C))] at d
  change (∑ i : SimpleClass Y.C, fusionFPDim ℂ i.rep ^ 2) = _ at d
  have root : Real.sqrt (∑ i : SimpleClass Y.C, ‖ribbonSimpleDimension s i‖ ^ 2) = m := by
    unfold PositiveRibbon at hs
    simp only [hs,Complex.norm_real,Real.norm_eq_abs,sq_abs,d,Real.sqrt_sq (Nat.cast_nonneg m)]
  rw [root,Complex.ofReal_natCast,div_eq_one_iff_eq nz]
  rfl

variable [Fintype (SimpleClass X.C)]

/-- DGNO 1.3, with the order of the p-group and positive Gauss sum in k. -/
theorem prime_power_double_iff_over (hp : p.Prime) :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = p^n ∧ IsTwistedDouble X G) ↔
      fusionGlobalFPDim (C := X.C) k = ((p^(n*2) : ℕ) : ℝ) ∧ IsIntegralFusion (C := X.C) k ∧
      ∃ s : RibbonStructure X.C, IntegralPerronRibbon k s ∧ positiveGaussSum k s = ↑(p^n : ℕ) := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k X.C
  let Y : Model ℂ := { C := D, nd := r.nondegenerate_iff.mp X.nd }
  let := SimpleClass.fintype ℂ Y.C
  have e : fusionGlobalFPDim (C := X.C) k = fusionGlobalFPDim (C := Y.C) ℂ := r.globalFPDim
  have a : HasLagrangianRepresentation k X.C ↔ HasLagrangianRepresentation ℂ Y.C :=
    r.lagrangian_iff X.nd
  rw [twistedDouble_order_iff,e,a,← twistedDouble_order_iff,prime_power_double_iff hp]
  constructor
  · rintro ⟨d,i,t,ht,ch⟩
    have j := r.symm.integral i
    obtain ⟨s,hs⟩ := j.perronRibbon
    refine ⟨d,j,s,hs,(r.gauss_nat_iff hs (ht.integralPerron i) _).mpr ?_⟩
    exact (charge_one_iff_gauss_nat (Y := Y) ht (by rw [d,pow_mul,Nat.cast_pow])).mp ch
  · rintro ⟨d,i,s,hs,g⟩
    have j := r.integral i
    obtain ⟨t,ht⟩ := integral_positive (X := Y) j
    refine ⟨d,j,t,ht,?_⟩
    exact (charge_one_iff_gauss_nat (Y := Y) (m := p^n) ht
      (by rw [d,pow_mul,Nat.cast_pow])).mpr ((r.gauss_nat_iff hs (ht.integralPerron j) _).mp g)

/-- The existential form includes the trivial p-group. -/
theorem p_group_double_iff_over (hp : p.Prime) :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G), IsPGroup p G ∧ IsTwistedDouble X G) ↔
      ∃ n : ℕ, fusionGlobalFPDim (C := X.C) k = ((p^(n*2) : ℕ) : ℝ) ∧
        IsIntegralFusion (C := X.C) k ∧
        ∃ s : RibbonStructure X.C, IntegralPerronRibbon k s ∧ positiveGaussSum k s = ↑(p^n : ℕ) := by
  let := Fact.mk hp
  constructor
  · rintro ⟨G,g,ft,a,t⟩
    obtain ⟨n,d⟩ := IsPGroup.iff_card.mp a
    rw [Nat.card_eq_fintype_card] at d
    exact ⟨n,(prime_power_double_iff_over hp).mp ⟨G,g,ft,d,t⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨G,g,ft,d,t⟩ := (prime_power_double_iff_over hp).mpr h
    exact ⟨G,g,ft,IsPGroup.iff_card.mpr ⟨n,by rw [Nat.card_eq_fintype_card,d]⟩,t⟩

end CatLib.Witt

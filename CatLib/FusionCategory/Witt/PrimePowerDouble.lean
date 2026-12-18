/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:39:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.NilpotentDouble
public import CatLib.FusionCategory.Witt.ReductionOrder
public import CatLib.FusionCategory.Witt.AnisotropicTwists
public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import Mathlib.GroupTheory.PGroup

/-! # The prime-power double criterion of Drinfeld, Gelaki, Nikshych and Ostrik -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {p n : ℕ}

/-- For integral categories we use the canonical ribbon with positive dimensions. -/
theorem integral_positive (i : IsIntegralFusion (C := X.C) ℂ) :
    ∃ r : RibbonStructure X.C, PositiveRibbon r :=
  pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (i.isWeaklyIntegral ℂ))

/-- The positive charge detects the trivial Witt class in the integral
square prime-power case. -/
theorem class_zero_of_prime_power_charge_one (hp : p.Prime)
    (d : fusionGlobalFPDim (C := X.C) ℂ = ((p^(n*2) : ℕ) : ℝ))
    (i : IsIntegralFusion (C := X.C) ℂ) {r : RibbonStructure X.C}
    (hr : PositiveRibbon r) (ch : multiplicativeCentralCharge r = 1) :
    classOf X = 0 := by
  have nil := nilpotent_of_primePower_of_charZero ℂ hp d
  have w := weaklyGroupTheoretical_of_groupTheoretical ℂ
    (groupTheoretical_of_integral_nilpotent_braided i nil)
  obtain ⟨Y,red,an,pt,eq⟩ := integral_representative (X := X) w i
  let := SimpleClass.fintype ℂ Y.C
  obtain ⟨s,hs⟩ := integral_positive (X := Y) (red.integral i)
  obtain ⟨j,dj⟩ := red.square_prime_power i hp d
  exact eq.trans (anisotropic_pointed_charge_one (X := Y) an pt hs
    ((charge_eq_of_class_eq eq hr hs).symm.trans ch) hp dj)

/-- DGNO, Theorem 1.3, retaining the order of the group in the conclusion. -/
theorem prime_power_double_iff (hp : p.Prime) :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = p^n ∧ IsTwistedDouble X G) ↔
      fusionGlobalFPDim (C := X.C) ℂ = ((p^(n*2) : ℕ) : ℝ) ∧ IsIntegralFusion (C := X.C) ℂ ∧
      ∃ r : RibbonStructure X.C, PositiveRibbon r ∧ multiplicativeCentralCharge r = 1 := by
  constructor
  · rintro ⟨G,g,ft,d,t⟩
    obtain ⟨r,hr⟩ := integral_positive (X := X) t.integral
    exact ⟨by simp only [t.dimension,d,pow_mul,Nat.cast_pow],t.integral,r,hr,
      charge_eq_one_of_class_zero t.isCenter.class_eq_zero hr⟩
  · rintro ⟨d,i,r,hr,ch⟩
    have c := (class_eq_zero_iff_isCenter X).mp
      (class_zero_of_prime_power_charge_one (X := X) hp d i hr ch)
    obtain ⟨G,g,ft,_,t⟩ := c.nilpotent_double i (nilpotent_of_primePower_of_charZero ℂ hp d)
    have a := t.dimension.symm.trans d
    rw [pow_mul] at a
    exact ⟨G,g,ft,Nat.pow_left_injective (by decide : 2 ≠ 0) (by exact_mod_cast a),t⟩

theorem p_group_double_iff (hp : p.Prime) :
    (∃ (G : Type) (_ : Group G) (_ : Fintype G), IsPGroup p G ∧ IsTwistedDouble X G) ↔
      (∃ n : ℕ, fusionGlobalFPDim (C := X.C) ℂ = ((p^(n*2) : ℕ) : ℝ)) ∧
      IsIntegralFusion (C := X.C) ℂ ∧
      ∃ r : RibbonStructure X.C, PositiveRibbon r ∧ multiplicativeCentralCharge r = 1 := by
  let := Fact.mk hp
  constructor
  · rintro ⟨G,g,ft,a,t⟩
    obtain ⟨n,d⟩ := IsPGroup.iff_card.mp a
    rw [Nat.card_eq_fintype_card] at d
    obtain ⟨e,b⟩ := (prime_power_double_iff (X := X) (n := n) hp).mp ⟨G,g,ft,d,t⟩
    exact ⟨⟨n,e⟩,b⟩
  · rintro ⟨⟨n,d⟩,a⟩
    obtain ⟨G,g,ft,b,t⟩ := (prime_power_double_iff (X := X) hp).mpr ⟨d,a⟩
    exact ⟨G,g,ft,IsPGroup.iff_card.mpr ⟨n,by rw [Nat.card_eq_fintype_card,b]⟩,t⟩

end CatLib.Witt

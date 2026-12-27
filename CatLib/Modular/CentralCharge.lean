/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:53:30 +08:00
-/
module

public import CatLib.Modular.HopfSeparation
public import CatLib.FusionCategory.Center.NegativeGaussSum
public import CatLib.Modular.CyclotomicRibbon
public import CatLib.FusionCategory.Center.BraidedPairLevel
public import CatLib.FusionCategory.Center.RibbonCenter

/-! # Multiplicative central charge of a complex modular category

The conjugate of the positive Gauss sum is the negative Gauss sum.
Their product gives the squared norm and their ratio is the square
of the multiplicative central charge.
See Davydov, Müger, Nikshych and Ostrik, §5.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

section Ribbon
variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [RigidCategory A]
  [Abelian A] [Linear ℂ A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]
  [Fintype (SimpleClass A)] (r : RibbonStructure A)
local notation "L" => SimpleClass A
local notation "g" => ribbonGaussSum r
local notation "d" => ribbonSimpleDimension r

/-- Multiplicative central charge `ξ(C) = τ⁺(C) / |τ⁺(C)|`.
For a modular category the denominator is the positive square root of its global dimension. -/
def multiplicativeCentralCharge : ℂ := g / (‖g‖ : ℂ)

/-- The center Gauss sum computes the squared absolute value of the Gauss sum
of a modular category, including categories without positive simple dimensions. -/
theorem gaussSum_mul_conj (hm : r.IsModular ℂ) :
    g * conj g = ∑ i : L, (d i)^2 := by
  let := FusionCategory.ofExisting ℂ A
  rw [← negativeGaussSum_eq_conj]
  exact positive_mul_negativeGaussSum ℂ r hm

/-- The Gauss sum of a modular category is nonzero. -/
theorem gaussSum_ne_zero (hm : r.IsModular ℂ) : g ≠ 0 := by
  intro hz
  have h := gaussSum_mul_conj r hm
  rw [hz,zero_mul] at h
  exact sphericalGlobalDimension_ne_zero _ r.isSpherical h.symm

/-- The normalization of the linear modular representation uses the
positive square root of the global dimension. -/
theorem gaussSum_norm_sq (hm : r.IsModular ℂ) :
    (‖g‖ : ℂ) ^ 2 = ∑ i : L, d i ^ 2 := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    gaussSum_mul_conj r hm]

theorem gaussSum_norm_ne_zero (hm : r.IsModular ℂ) : (‖g‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussSum_ne_zero r hm))

/-- The positive square root is `|τ⁺(C)| = √(∑ i, |dᵢ|²)`. -/
theorem gaussSum_norm (hm : r.IsModular ℂ) :
    ‖g‖ = Real.sqrt (∑ i : L, ‖d i‖^2) := by
  have h : ‖g‖^2 = ∑ i : L, ‖d i‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
      ribbonSimpleDimension_real,←sq]
    rw [mul_comm,gaussSum_mul_conj r hm]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The usual formula `ξ(C) = (∑ i, θᵢ dᵢ²) / √(∑ i, |dᵢ|²)`. -/
theorem multiplicativeCentralCharge_eq (hm : r.IsModular ℂ) :
    multiplicativeCentralCharge r =
      (∑ i : L, twistScalar ℂ r i * d i ^ 2) / (Real.sqrt (∑ i : L, ‖d i‖ ^ 2) : ℂ) := by
  rw [multiplicativeCentralCharge, gaussSum_norm r hm]
  rfl

/-- Central charge lies on the unit circle. -/
theorem multiplicativeCentralCharge_norm (hm : r.IsModular ℂ) :
    ‖multiplicativeCentralCharge r‖ = 1 := by
  rw [multiplicativeCentralCharge,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (gaussSum_ne_zero r hm))

/-- The ratio of Gauss sums realizes the square of the normalized charge. -/
theorem multiplicativeCentralCharge_sq (hm : r.IsModular ℂ) :
    letI := FusionCategory.ofExisting ℂ A
    multiplicativeCentralCharge r ^ 2 = positiveGaussSum ℂ r / negativeGaussSum ℂ r := by
  let := FusionCategory.ofExisting ℂ A
  rw [multiplicativeCentralCharge, div_pow, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, negativeGaussSum_eq_conj]
  change g ^ 2 / (g * conj g) = g / conj g
  rw [sq, mul_div_mul_left _ _ (gaussSum_ne_zero r hm)]

end Ribbon
section Center
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)

include hs ht in
/-- Every spherical center has central charge one for its induced twist. -/
theorem center_centralCharge : multiplicativeCentralCharge r = 1 := by
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  have nz := sphericalGlobalDimension_ne_zero p hs
  have h : ribbonGaussSum r = ((∑ i : SimpleClass C, ‖d i‖^2 : ℝ) : ℂ) := by
    rw [centerGaussSum_eq_dimension p hs r ht,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    dsimp [d]
    rw [sphericalDimension_real p hs, sq]
  have pos : 0 ≤ ∑ i : SimpleClass C, ‖d i‖^2 := by positivity
  have ne : ribbonGaussSum r ≠ 0 := (centerGaussSum_eq_dimension p hs r ht).symm ▸ nz
  rw [multiplicativeCentralCharge, h, Complex.norm_real, Real.norm_of_nonneg pos]
  exact div_self (h ▸ ne)

end Center

end CatLib.FusionCenter

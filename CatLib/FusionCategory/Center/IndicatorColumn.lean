/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:27:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Center.CharacterProjector

/-! # Second-indicator coordinates of character columns

The vacuum case of (4.2) in Palcoux, *Grothendieck rings of rank 5*,
§4.1, p. 6, with either twist convention.  The restriction identity works
for every spherical complex fusion category, without a rank assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory CharacterProjector
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)]
  [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "I" => SimpleClass C
local notation "T" => twistScalar ℂ r
local notation "S" => centerNormalizedS p r
local notation "u" => (fusionUnitClass (C := Center C) ℂ)

include hs ht in
/-- The second indicator is unchanged when the twist is inverted. -/
theorem inverse_indicator (i : I) :
    ∑ c : L, ((T c)⁻¹ ^ 2 * S c u) * coeff c i = secondIndicator p i.rep := by
  have real (b : L) : conj (S b u) = S b u := by
    have swap : S b u = S u b := congrArg (· / _) (sMatrix_swap r b u)
    simp only [swap, vacuum_entry, centerDimension_eq_pivotalDimension p r ht]
    simp only [map_div₀, map_sum, map_pow, sphericalDimension_real p hs]
  have inv (b : L) : conj (T b) = (T b)⁻¹ := by
    obtain ⟨n, hn, eq⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one eq hn.ne')).symm
  have h : conj (secondIndicator p i.rep) = secondIndicator p i.rep := by
    rcases secondIndicator_simple p i.rep with e | e | e <;> simp [e]
  simpa only [map_sum, map_mul, map_pow, map_natCast, real, inv, h] using
    congrArg (starRingEnd ℂ) (indicator p hs r ht i)

/-- Pair a transfer row with a column through the restriction matrix. -/
theorem restriction_column
    (χ : GrothendieckRing C →+* ℂ) (a : L)
    (row : ∀ W : L, S a W = χ (GrothendieckRing.of W.rep.1) / dualCodegree χ) (f : L → ℂ) :
    ∑ b : L, f b * S b a =
      (∑ i : I, (∑ b : L, f b * coeff b i) * χ (GrothendieckRing.of i.rep)) / dualCodegree χ := by
  have column (b : L) : S b a =
      (∑ i : I, (coeff b i : ℂ) * χ (GrothendieckRing.of i.rep)) / dualCodegree χ := by
    rw [show S b a = S a b from congrArg (· / _) (sMatrix_swap r b a), row,
      GrothendieckRing.of_eq_sum_simples ℂ b.rep.1]
    simp [coeff, zsmul_eq_mul]
  simp only [column, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

include hs ht in
/-- The second Frobenius–Schur row of the squared-twist word. -/
theorem indicator_column
    (χ : GrothendieckRing C →+* ℂ) (a : L)
    (row : ∀ W : L, S a W = χ (GrothendieckRing.of W.rep.1) / dualCodegree χ) :
    ∑ b : L, S u b * T b ^ 2 * S b a =
      (∑ i : I, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep)) / dualCodegree χ := by
  have swap (b : L) : S u b * T b ^ 2 = T b ^ 2 * S b u := by
    rw [show S u b = S b u from congrArg (· / _) (sMatrix_swap r u b), mul_comm]
  simp_rw [swap]
  rw [restriction_column p r χ a row (fun b => T b ^ 2 * S b u)]
  simp only [indicator p hs r ht]

include hs ht in
/-- The inverse squared-twist convention used by the congruence action. -/
theorem inverse_indicator_column
    (χ : GrothendieckRing C →+* ℂ) (a : L)
    (row : ∀ W : L, S a W = χ (GrothendieckRing.of W.rep.1) / dualCodegree χ) :
    ∑ b : L, S u b * (T b)⁻¹ ^ 2 * S b a =
      (∑ i : I, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep)) / dualCodegree χ := by
  have swap (b : L) : S u b * (T b)⁻¹ ^ 2 = (T b)⁻¹ ^ 2 * S b u := by
    rw [show S u b = S b u from congrArg (· / _) (sMatrix_swap r u b), mul_comm]
  simp_rw [swap]
  rw [restriction_column p r χ a row (fun b => (T b)⁻¹ ^ 2 * S b u)]
  simp only [inverse_indicator p hs r ht]

end CatLib.FusionCenter.Restriction

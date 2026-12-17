/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Codegrees.CodegreeCharacters
public import CatLib.FusionCategory.Indicators.FrobeniusSchur

/-! # The second central moment and the base indicators

The Gauss sum at arbitrary order computes the weighted traces on central
induction. At order two the induction trace identity is the remaining
categorical input for the signed moment estimate.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.RankTwo
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The real moment at any order is determined by the twist traces on
the inductions of the base simples. -/
theorem center_moment_pow (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (n : ℕ) :
    let D := ∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re ^ 2
    let w := fun b : SimpleClass (Center C) => (ribbonTrace ℂ r b.rep (𝟙 b.rep)).re ^ 2 / D ^ 2
    let c := fun b : SimpleClass (Center C) => (twistScalar ℂ r b).re
    moment w c n = (∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re * (inductionTwistTrace r i n).re) / D ^ 2 := by
  intro D w c
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  let z (b : SimpleClass (Center C)) := ribbonTrace ℂ r b.rep (𝟙 b.rep)
  let τ (b : SimpleClass (Center C)) := twistScalar ℂ r b
  have dr (i) : ((d i).re : ℂ) = d i := Complex.conj_eq_iff_re.mp (sphericalDimension_real p h i.rep)
  have zr (b) : ((z b).re : ℂ) = z b := by
    apply Complex.conj_eq_iff_re.mp
    dsimp only [z]
    rw [centerDimension_eq_pivotalDimension p r ht]
    exact sphericalDimension_real p h _
  have norm (b) : Complex.normSq (τ b) = 1 := by
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one he hm.ne', one_pow]
  have zl (b) : (z b ^ 2 * τ b ^ n).re = (z b).re ^ 2 * cosinePower n (τ b).re := by
    rw [cosinePower_re _ (norm b)]
    conv_lhs => rw [← zr b, ← Complex.ofReal_pow]
    exact Complex.re_ofReal_mul _ _
  have dl (i) : (d i * inductionTwistTrace r i n).re = (d i).re * (inductionTwistTrace r i n).re := by
    conv_lhs => rw [← dr i]
    exact Complex.re_ofReal_mul _ _
  have eq : ∑ b, (z b ^ 2 * τ b ^ n).re = ∑ i, (d i * inductionTwistTrace r i n).re := by
    simpa only [Complex.re_sum] using congrArg Complex.re (center_gaussSum_pow p r ht n)
  simp_rw [zl, dl] at eq
  change (∑ b, ((z b).re ^ 2 / D ^ 2) * cosinePower n (τ b).re) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, eq]

/-- If the squared-twist trace on each induced simple is its second
indicator times the global dimension, the real second moment is bounded
by the sum of the absolute simple dimensions divided by the global dimension. -/
theorem center_secondMoment_le_of_induction_trace (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) :
    let D := ∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re ^ 2
    let w := fun b : SimpleClass (Center C) => (ribbonTrace ℂ r b.rep (𝟙 b.rep)).re ^ 2 / D ^ 2
    let c := fun b : SimpleClass (Center C) => (twistScalar ℂ r b).re
    (∀ i : SimpleClass C, inductionTwistTrace r i 2 = (D : ℂ) * secondIndicator p i.rep) →
      moment w c 2 ≤ (∑ i : SimpleClass C, |(pivotalDimension ℂ p i.rep).re|) / D := by
  intro D w c tr
  let d (i : SimpleClass C) := (pivotalDimension ℂ p i.rep).re
  have pos : 0 < D := (center_moment_zero_one p h r ht).1
  have entry (i : SimpleClass C) : d i * (inductionTwistTrace r i 2).re ≤ |d i| * D := by
    rw [tr, Complex.re_ofReal_mul, mul_comm D, ← mul_assoc]
    rcases secondIndicator_simple p i.rep with hi | hi | hi
    · simpa [hi] using mul_nonneg (abs_nonneg (d i)) pos.le
    · simpa [hi] using mul_le_mul_of_nonneg_right (le_abs_self (d i)) pos.le
    · simpa [hi] using mul_le_mul_of_nonneg_right (neg_le_abs (d i)) pos.le
  rw [center_moment_pow p h r ht]
  change (∑ i, d i * (inductionTwistTrace r i 2).re) / D ^ 2 ≤ (∑ i, |d i|) / D
  calc
    _ ≤ ((∑ i, |d i|) * D) / D ^ 2 := by
      rw [Finset.sum_mul]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => entry i) (sq_nonneg _)
    _ = _ := by field_simp


/-- For a positive spherical dimension character the second induction trace
identity suffices for the self-dual rank-three estimate of Proposition 5.1. -/
theorem twoMomentBound_of_induction_trace (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (P : Parameters) (l : Fin 3 ≃ SimpleClass C) (hl : l 0 = fusionUnitClass ℂ)
    (tab : categoryTable ℂ l = selfDualTable P.k P.l P.m P.n)
    (positive : ∀ i : SimpleClass C, 0 ≤ (pivotalDimension ℂ p i.rep).re)
    (tr : ∀ i : SimpleClass C, inductionTwistTrace r i 2 =
      ((∑ j : SimpleClass C, (pivotalDimension ℂ p j.rep).re ^ 2 : ℝ) : ℂ) * secondIndicator p i.rep) :
    P.TwoMomentBound (pivotalDimension ℂ p (l 1).rep).re (pivotalDimension ℂ p (l 2).rep).re := by
  apply center_twoMomentBound_of_second p h r ht P l hl tab
  have upper := center_secondMoment_le_of_induction_trace p h r ht tr
  have one : pivotalDimension ℂ p (l 0).rep = 1 := by
    rw [hl]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have total : ∑ i : SimpleClass C, |(pivotalDimension ℂ p i.rep).re| =
      1 + (pivotalDimension ℂ p (l 1).rep).re + (pivotalDimension ℂ p (l 2).rep).re := by
    simp_rw [abs_of_nonneg (positive _)]
    rw [← Equiv.sum_comp l, Fin.sum_univ_three, one, Complex.one_re]
  exact total ▸ upper

end CatLib.RankThree

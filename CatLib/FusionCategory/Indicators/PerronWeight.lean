/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:45:52 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.Frobenius.Statements
public import Mathlib.Algebra.Order.Chebyshev
public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum
public import CatLib.FusionCategory.Sphericalization.DimensionComparison

/-! # The Perron and second-indicator weights in the dimension field

We use the normalizations `x = 1/D` and `y = d(ν)/D` of Palcoux,
*Grothendieck rings of rank 5*, §§5.1–5.2. Cauchy–Schwarz gives both
the full-rank estimate and the sharper estimate with the unit term removed.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "K" => dimensionField C
local notation "I" => SimpleClass C
local notation "D" => (fusionGlobalFPDim (C:=C) ℂ)

/-- Reciprocal of the global Frobenius–Perron dimension as a field element. -/
def perronReciprocal : K :=
  ⟨(D:ℂ)⁻¹, (K).inv_mem globalFPDim_mem_dimensionField⟩

@[simp] theorem perronReciprocal_val : (perronReciprocal C : ℂ) = (D:ℂ)⁻¹ := rfl

theorem perronReciprocal_re : (perronReciprocal C : ℂ).re = D⁻¹ := by
  rw [perronReciprocal_val, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem perronReciprocal_pos : 0 < (perronReciprocal C : ℂ).re := by
  rw [perronReciprocal_re]
  exact inv_pos.mpr (fusionGlobalFPDim_pos (C:=C))

variable {C} (p : PivotalStructure C) (hs : p.IsSpherical)
  (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

include hs in
/-- A spherical pivot differs from the chosen lift by at most a sign. -/
theorem pivotal_eq_signed (i : I) :
    pivotalDimension ℂ p i.rep = simpleDimension C i ∨
    pivotalDimension ℂ p i.rep = -simpleDimension C i := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← Frobenius.squaredNorm_eq_pivotal_sq p hs (X:=i.rep) (BalancedCover.comparison.app i.rep)]
  exact squaredNorm_of_balanced ℂ (BalancedCover.balanced_simple i.rep)

include hs in
theorem pivotal_mem_dimensionField (i : I) : pivotalDimension ℂ p i.rep ∈ K := by
  have mem : simpleDimension C i ∈ K := subset_adjoin ℚ _ ⟨i, rfl⟩
  rcases pivotal_eq_signed p hs i with h | h
  · rw [h]; exact mem
  · rw [h]; exact (K).neg_mem mem

include hs hp in
theorem perron_mem_dimensionField (i : I) : (fusionFPDim ℂ i.rep : ℂ) ∈ K := by
  rw [← hp]
  exact pivotal_mem_dimensionField p hs i

/-- The normalized indicator sum in the field of a positive spherical model. -/
def indicatorPerron (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) : K :=
  ⟨(∑ i : I, secondIndicator p i.rep * (fusionFPDim ℂ i.rep : ℂ)) / (D:ℂ), by
    apply (K).div_mem _ globalFPDim_mem_dimensionField
    apply (K).sum_mem
    intro i _
    apply (K).mul_mem _ (perron_mem_dimensionField p hs hp i)
    rcases secondIndicator_simple p i.rep with h | h | h <;> simp [h]⟩

theorem indicatorPerron_val :
    (indicatorPerron p hs hp : ℂ) =
      (∑ i : I, secondIndicator p i.rep * (fusionFPDim ℂ i.rep : ℂ)) / (D:ℂ) := rfl

theorem indicatorPerron_real : conj (indicatorPerron p hs hp : ℂ) = (indicatorPerron p hs hp : ℂ) := by
  have fixed (i : I) : conj (secondIndicator p i.rep) = secondIndicator p i.rep := by
    rcases secondIndicator_simple p i.rep with h | h | h <;> simp [h]
  simp only [indicatorPerron_val, map_div₀, map_sum, map_mul, fixed, Complex.conj_ofReal]

private theorem indicator_partial (s : Finset I) :
    ‖(∑ i ∈ s, secondIndicator p i.rep * (fusionFPDim ℂ i.rep : ℂ)) / (D:ℂ)‖^2 ≤
      s.card * D⁻¹ := by
  have hd : 0 < D := fusionGlobalFPDim_pos
  have le : ‖∑ i ∈ s, secondIndicator p i.rep * (fusionFPDim ℂ i.rep : ℂ)‖ ≤
      ∑ i ∈ s, fusionFPDim ℂ i.rep := by
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    have h := (fusionFPDim_rep_pos ℂ i).le
    rcases secondIndicator_simple p i.rep with e | e | e <;> simp [e, abs_of_nonneg h, h]
  have rest : ∑ i ∈ s, fusionFPDim ℂ i.rep ^ 2 ≤ D := by
    rw [fusionGlobalFPDim_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => sq_nonneg _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_pow]
  apply (div_le_iff₀ (by positivity : 0 < D^2)).mpr
  calc
    _ ≤ (∑ i ∈ s, fusionFPDim ℂ i.rep)^2 := pow_le_pow_left₀ (norm_nonneg _) le 2
    _ ≤ s.card * ∑ i ∈ s, fusionFPDim ℂ i.rep ^ 2 :=
      sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => fusionFPDim ℂ i.rep)
    _ ≤ s.card * D := mul_le_mul_of_nonneg_left rest (Nat.cast_nonneg _)
    _ = _ := by field_simp

/-- The dimension-vector Cauchy–Schwarz estimate, valid at every rank. -/
theorem indicatorPerron_norm_le :
    ‖(indicatorPerron p hs hp : ℂ)‖ ≤
      Real.sqrt (Fintype.card I * (perronReciprocal C : ℂ).re) := by
  rw [indicatorPerron_val, perronReciprocal_re]
  apply Real.le_sqrt_of_sq_le
  simpa only [Finset.card_univ] using indicator_partial p Finset.univ

/-- The tensor unit has weight `x` and the other four labels have total
indicator contribution of norm at most `2√x`. -/
theorem indicatorPerron_sharp_norm_le (rank : Fintype.card I = 5) :
    ‖(indicatorPerron p hs hp : ℂ)‖ ≤ (perronReciprocal C : ℂ).re +
      2 * Real.sqrt (perronReciprocal C : ℂ).re := by
  let u := fusionUnitClass (C := C) ℂ
  let s := Finset.univ.erase u
  have card : s.card = 4 := by simp [s, Finset.card_erase_of_mem, rank]
  have unit : secondIndicator p u.rep * (fusionFPDim ℂ u.rep : ℂ) = 1 := by
    rw [secondIndicator_iso p (fusionUnitClassRepIso ℂ), secondIndicator_unit,
      fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit, Complex.ofReal_one, one_mul]
  have hd : 0 < D := fusionGlobalFPDim_pos
  rw [indicatorPerron_val, perronReciprocal_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    unit, add_div]
  apply (norm_add_le ..).trans
  apply add_le_add
  · simp [abs_of_pos hd]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ D⁻¹)]
    have h := indicator_partial p s
    rwa [card, Nat.cast_ofNat, show (4:ℝ) = 2^2 by norm_num] at h

end CatLib.IntrinsicSphericalization

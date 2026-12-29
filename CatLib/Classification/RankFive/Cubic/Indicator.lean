/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:13:07 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Projection
public import CatLib.Classification.RankFive.Indicators
public import CatLib.FusionCategory.Indicators.CharacterParity
public import CatLib.FusionCategory.Indicators.CharacterCoefficient

/-! # The residual rational indicator rows in a cubic orbit -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector CyclicCubic
open InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "K" => dimensionField C

open FusionCenter
namespace Case

variable (P : Case C)
variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "Y" => indicatorPerron p hs hp

/-- Evaluate the indicator vector at the unit using the full character family.
The Perron orbit contributes the field trace of the normalized indicator sum. -/
theorem indicator_split :
    (tr (P.F.vector Y) : ℂ) +
      ((∑ i : I, secondIndicator p i.rep * P.χ (GrothendieckRing.of i.rep)) / (P.r : ℂ) +
       (∑ i : I, secondIndicator p i.rep * P.ψ (GrothendieckRing.of i.rep)) / (P.t : ℂ)) = 1 := by
  let := Fintype.ofEquiv _ (rowEquiv P.rank)
  have total := indicatorCoefficient_sum p ((row_card P.rank).trans P.rank.symm)
  have per (j : Fin 3) : indicatorCoefficient p (perron P.F j) =
      (P.F.vector Y j : ℂ) := by
    rw [P.F.ofReal (Y).property,perron,indicatorCoefficient_comp,
      indicatorCoefficient_perron p hs hp]
    rfl
  rw [P.sum P.pu] at total
  simp only [per,Fin.sum_univ_three] at total
  simpa only [tr,Complex.ofReal_add,indicatorCoefficient,P.first,P.second] using total

theorem indicator_odd (hr : Odd P.r) (ht : Odd P.t) :
    tr (P.F.vector Y) = 1 - ((P.r : ℝ)⁻¹ + (P.t : ℝ)⁻¹) := by
  have h := P.indicator_split p hs hp
  rw [odd_codegree_indicator P.rank p hs P.χ P.first hr,
    odd_codegree_indicator P.rank p hs P.ψ P.second ht,one_div,one_div] at h
  apply Complex.ofReal_injective
  push_cast
  linear_combination h

/-- Unequal codegrees prevent the two residual rows from being exchanged. -/
theorem integral_second (ne : P.r ≠ P.t) : isIntegralRow P.ψ := by
  apply isIntegralRow_of_fixed
  intro σ
  rcases P.paired' P.pu σ with e|e
  · exact e
  have h := Codegree.codegree_eq_of_mem_orbit (Codegree.comp_mem_rowOrbit P.ψ σ) P.second
  rw [e,P.first] at h
  exact (ne (by exact_mod_cast h)).elim

theorem indicator_mixed (hr : P.r = 3) (ht : P.t = 4 ∨ P.t = 6) :
    ∃ k : ℤ, tr (P.F.vector Y) = 2/3 + 2*k/P.t := by
  obtain ⟨k,hk⟩ := indicator_even p P.ψ P.second (P.integral_second (by omega))
    (by rcases ht with h|h <;> rw [h] <;> decide)
  have h := P.indicator_split p hs hp
  rw [odd_codegree_indicator P.rank p hs P.χ P.first (by rw [hr]; decide),hr,hk] at h
  refine ⟨-k,?_⟩
  apply Complex.ofReal_injective
  push_cast at h ⊢
  linear_combination h

/-- The remaining indicator conditions follow from the trace estimate. -/
theorem indicator (lower : 2 * |tr (P.F.vector (perronReciprocal C)) - 3/5| + 1/5 ≤
    tr (P.F.vector Y)) : Indicator P.r P.t (tr (P.F.vector Y)) := by
  rw [P.reciprocal_vector,eq_sub_of_add_eq P.reciprocal] at lower
  exact ⟨lower,P.indicator_odd p hs hp,P.indicator_mixed p hs hp⟩

end Case

end CatLib.RankFive.Cubic

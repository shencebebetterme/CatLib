/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticBounds
public import CatLib.Classification.RankFour.QuarticBiquadratic
public import CatLib.Classification.RankFour.QuarticOutside
public import CatLib.Classification.RankFour.QuarticCorrectionCensus

/-! # The dimension bounds in the rank-four sphericality argument

Section 10 applies the quadratic and quartic dimension cutoffs to the
fusion coefficients entering the finite census. The quartic comparison
uses the two moment budgets and the finite conjugate estimate of Lemma 9.4.
-/

@[expose] public section
namespace Papers.RankFour

open CategoryTheory CatLib CatLib.RankFour
open CatLib.SelfDualSphericalization CatLib.FusionCenter
open scoped Polynomial

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The quartic comparison at the end of §9. The two cases give the
ordinary and signed reciprocal-square budgets and the correction from
the three conjugates other than the identity. -/
theorem quartic_census (hr : Fintype.card (SimpleClass C) = 4) (p q α : Fin 4 → ℝ)
    (identity : p 0 = 1/fusionGlobalFPDim (C := C) ℂ)
    (psum : ∑ i, p i = 1) (qsum : ∑ i, q i = 1) (ratio : ∀ i, p i = α i*q i)
    (cases :
      ((∑ i, (p i)^2)+(∑ i, (q i)^2) ≤ 4/5 ∧ q 0 < 1/150 ∧
        (∑ i : Fin 3, (1/3*α i.succ+1/2)^2/((α i.succ)^2+1)) < 17/20) ∨
      (5*(∑ i, (p i)^2)+4*(∑ i, (q i)^2) ≤ 15/4 ∧ q 0 < 1/80 ∧
        (∑ i : Fin 3, (α i.succ+3)^2/(5*(α i.succ)^2+4)) < 41/10)) :
    fusionGlobalFPDim (C := C) ℂ < 950 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 := by
  have bound := QuarticBounds.quartic_cutoff_of_conjugate_estimate p q α psum qsum ratio cases
  rw [identity] at bound
  have cutoff : fusionGlobalFPDim (C := C) ℂ < 950 := by
    linarith only [(lt_div_iff₀ (fusionGlobalFPDim_pos (C := C))).mp bound]
  exact ⟨cutoff, census_cutoff hr (cutoff.trans (by norm_num))⟩

open QuarticBounds QuarticBounds.Biquadratic

/-- In the exceptional biquadratic field the central unit trace estimates
and the integral-basis constraints suffice for the §9 cutoff. Both the
trace bound of 16 and the correction bound of 41/10 are derived here. -/
theorem biquadratic_census (hr : Fintype.card (SimpleClass C) = 4)
    (p q : Fin 4 → ℝ) (v : Coordinates) (arithmetic : v.integralData)
    (identity : p 0 = 1/fusionGlobalFPDim (C := C) ℂ)
    (positive : ∀ i, 0 < p i) (psum : ∑ i, p i = 1) (qsum : ∑ i, q i = 1)
    (ratio : ∀ i, p i = v.conjugate i*q i) (least : ∀ i, v.conjugate 0 ≤ v.conjugate i)
    (order₀ : p 0 ≤ q 0) (order₁ : q 0 ≤ q 1) (order₂ : q 1 ≤ q 2) (order₃ : q 1 ≤ q 3)
    (norm : q 0*q 1*q 2*q 3 ≤ p 0*p 1*p 2*p 3)
    (budget : 5*(∑ i, (p i)^2)+4*(∑ i, (q i)^2) ≤ 15/4)
    (trace : 1/q 0+1/q 1+1/q 2+1/q 3 ≤ 1/p 0+1/p 1+1/p 2+1/p 3)
    (pairing : 1 ≤ (p 0*p 1)*(1/q 0+1/q 1)+(p 2*p 3)*(1/q 2+1/q 3)) :
    fusionGlobalFPDim (C := C) ℂ < 950 ∧
      ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 := by
  by_cases small : p 0 ≤ 1/950
  · have q0 := (positive 0).trans_le order₀
    have q1 := q0.trans_le order₁
    have qpos : ∀ i, 0 < q i := by
      intro i
      fin_cases i
      exacts [q0,q1,q1.trans_le order₂,q1.trans_le order₃]
    have value (i) : v.conjugate i = p i/q i := (eq_div_iff (qpos i).ne').mpr (ratio i).symm
    have tr := v.trace
    simp only [Fin.sum_univ_four,value] at tr
    obtain ⟨r,_,t⟩ := fixed_trace_bounds _ _ _ _ _ _ _ _ v.t (positive 0) (positive 1)
      (positive 2) (positive 3) small order₀ order₁ order₂ order₃
      (by simpa [Fin.sum_univ_four,add_assoc] using psum)
      (by simpa [Fin.sum_univ_four,add_assoc] using qsum) norm
      (by simpa [Fin.sum_univ_four,squareSum,add_assoc] using budget) trace pairing
      (by simpa [add_assoc] using tr)
    have cut := correction_lt v ⟨t,arithmetic⟩ least (by rw [value]; exact (div_le_one q0).mpr order₀)
    exact quartic_census hr p q v.conjugate identity psum qsum ratio (Or.inr ⟨budget,r,cut⟩)
  · have large : 1/950 < 1/fusionGlobalFPDim (C := C) ℂ := identity ▸ lt_of_not_ge small
    have cut : fusionGlobalFPDim (C := C) ℂ < 950 := by
      linarith only [(lt_div_iff₀ (fusionGlobalFPDim_pos (C := C))).mp large]
    exact ⟨cut,census_cutoff hr (cut.trans (by norm_num))⟩

/-- In the quartic branch omitting √2, the hypotheses on the category
alone imply the dimension and multiplication bounds used in the census. -/
theorem quartic_census_of_no_sqrt_two (hr : Fintype.card (SimpleClass C)=4)
    (sd : SelfDualSimples C)
    (degree : Module.finrank ℚ (IntermediateField.adjoin ℚ {(fusionGlobalFPDim (C := C) ℂ:ℂ)})=4)
    (ns : ¬AdmitsSphericalStructure C) (out : (Real.sqrt 2:ℂ) ∉ signedDimensionField sd) :
    fusionGlobalFPDim (C := C) ℂ < 950 ∧
    ∀ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 31 := by
  obtain ⟨e,u,_⟩ := category_number_duality ℂ hr
  have cut := quartic_dimension_lt_of_check QuarticBounds.Outside.checkedThrough41 sd e u degree ns out
  exact ⟨cut,census_cutoff hr (cut.trans (by norm_num))⟩

end Papers.RankFour

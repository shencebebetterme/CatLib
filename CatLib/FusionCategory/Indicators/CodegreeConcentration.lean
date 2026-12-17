/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:09:38 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GlobalCodegreeMoments

/-! # Concentration of reciprocal formal codegrees

The variance calculation in §5.1 of Dong–Palcoux–Plessis works with any
number of character rows. A complete character table supplies their first
moment. The second moment comes from induction and the indicator bounds.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical

/-- The sum of squared deviations about the mean recovers the second moment.
Each individual squared deviation is at most the fraction (n−1)/n of the total. -/
theorem finset_centered_squares {ι : Type*} (s : Finset ι) (q : ι → ℝ) {j : ι} (hj : j ∈ s) :
    let n : ℝ := s.card
    let m := (∑ i ∈ s, q i) / n
    let V := ∑ i ∈ s, (q i - m)^2
    V + n*m^2 = ∑ i ∈ s, q i^2 ∧ n*(q j - m)^2 ≤ (n-1)*V := by
  classical
  intro n m V
  have pos : 0 < n := by
    dsimp only [n]
    exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩
  have mean : m*n = ∑ i ∈ s, q i := div_mul_cancel₀ _ pos.ne'
  have centered : ∑ i ∈ s, (q i-m) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←mean]
    change m*n-n*m=0
    ring
  constructor
  · dsimp only [V]
    simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
      ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    rw [←mean]
    change _ - 2 * (m * n) * m + n * m^2 + n * m^2 = _
    ring
  · let t := s.erase j
    have count : (t.card : ℝ) + 1 = n := by
      dsimp only [t,n]
      exact_mod_cast Finset.card_erase_add_one hj
    have sum := Finset.sum_erase_add s (fun i => q i-m) hj
    have sumsq := Finset.sum_erase_add s (fun i => (q i-m)^2) hj
    rw [centered] at sum
    have rest : ∑ i ∈ t, (q i-m) = -(q j-m) := eq_neg_of_add_eq_zero_left sum
    have restsq : ∑ i ∈ t, (q i-m)^2 = V-(q j-m)^2 := eq_sub_of_add_eq sumsq
    have cs := sq_sum_le_card_mul_sum_sq (s := t) (f := fun i => q i-m)
    rw [rest,restsq,neg_sq,show (t.card : ℝ)=n-1 by linarith] at cs
    nlinarith only [cs]

namespace FusionCenter
open CategoryTheory CharacterProjector
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- After any one row is removed from a complete character table, both the
variance of the remaining reciprocals and the deviation of each individual
reciprocal are controlled at arbitrary rank. In §5.1 the removed row is
Frobenius–Perron and three characters remain. -/
theorem pseudoUnitary_codegree_concentration (pu : IsPseudoUnitary C)
    (χ : SimpleClass C → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (a j : SimpleClass C) (ne : j ≠ a) :
    let D := fusionGlobalFPDim (C:=C) ℂ
    let S := (∑ i : SimpleClass C, fusionFPDim ℂ i.rep) - 1
    let q (i) := ((dualCodegree (χ i)).re)⁻¹
    let t := Finset.univ.erase a
    let n : ℝ := t.card
    let m := (1-q a)/n
    let V := ∑ i ∈ t, (q i-m)^2
    9*D*V ≤ 3*D+6+2*S-9*D*(q a^2+n*m^2) ∧ n*(q j-m)^2 ≤ (n-1)*V := by
  classical
  intro D S q t n m V
  have distinct : Function.Injective χ := by
    intro i k eq
    by_contra diff
    obtain ⟨l,hl⟩ := sep i k diff
    exact hl (DFunLike.congr_fun eq _)
  have total : ∑ i, q i = 1 := sum_inv_dualCodegrees χ distinct
  have rest : ∑ i ∈ t, q i = 1-q a :=
    eq_sub_of_add_eq ((Finset.sum_erase_add Finset.univ q (Finset.mem_univ a)).trans total)
  obtain ⟨var,coord⟩ := finset_centered_squares t q (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩)
  rw [rest] at var coord
  change V+n*m^2 = ∑ i ∈ t, q i^2 at var
  have sqsum := Finset.sum_erase_add Finset.univ (fun i => q i^2) (Finset.mem_univ a)
  have squares : ∑ i, q i^2 = q a^2+n*m^2+V := by linarith only [var,sqsum]
  have bound := (pseudoUnitary_global_reciprocal_square_bounds pu χ sep).1
  change 9*(D^2*(∑ i,q i^2)-D) ≤ D*(3*(D-1)+2*S) at bound
  rw [squares] at bound
  refine ⟨(mul_le_mul_iff_right₀ (fusionGlobalFPDim_pos (C:=C))).mp ?_,coord⟩
  nlinarith only [bound]

end FusionCenter
end CatLib

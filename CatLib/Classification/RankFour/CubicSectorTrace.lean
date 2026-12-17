/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:21:03 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicReciprocalTraces
public import CatLib.Classification.RankFour.CubicInducedUnit

/-! # The corrected weight of one rational-plus-cubic character orbit -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open IntermediateField
open scoped ComplexConjugate Classical

/-- The two contributions in (8.7) of a single family of four formal
codegrees: the uncorrected squared mass and the rational correction. -/
theorem CubicFrame.sector_trace {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d) (ch : P.IsCharacter d)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K] (gen : adjoin ℚ (Set.range d)=K)
    (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K),τ i x=σ i x) :
    let H := cubicCodegrees F.r F.τ d
    let x (i : Fin 4) := (H i)⁻¹
    let a (j : Fin 4) (i : Fin 3) := (τ i ((2*H j)⁻¹)).re
    2*(∑ j,((∑ i,a j i^2) - (∑ i,a j i)^2/3 + (∑ i,a j i)/6))=
      (3/2)*(∑ j,(x j).re^2)+(x 0).re-2*(x 0).re^2 := by
  intro H x a
  let p := (x 0).re
  let t := ∑ j : Fin 3,(x j.succ).re^2
  obtain ⟨real,_,col⟩ := F.reciprocal_vector ch
  have val (j) : ((x j).re:ℂ)=x j := real j
  have fixed (φ : ℂ ≃ₐ[ℚ] ℂ) : φ (x 0)=x 0 := by
    change φ ((∑ k,(F.r k:ℂ)^2)⁻¹) = _
    simp only [map_inv₀,map_sum,map_pow,map_intCast];rfl
  have allreal (φ : ℂ ≃ₐ[ℚ] ℂ) (j : Fin 4) : ((φ (x j)).re:ℂ)=φ (x j) := by
    cases j using Fin.cases with
    | zero => rw [fixed,val]
    | succ j =>
      let v (k) := φ (F.τ j (d k))
      have ch' : P.IsCharacter v := ⟨by simp [v,ch.1],fun a b => by
        simpa [v] using congrArg φ (congrArg (F.τ j) (ch.2 a b))⟩
      have eq : φ (x j.succ) = ((∑ k,(v k).re^2:ℝ)⁻¹:ℝ) := by
        change φ ((F.τ j (∑ k,d k^2))⁻¹)=_
        simp only [map_inv₀,map_sum,map_pow,Complex.ofReal_inv,Complex.ofReal_sum,Complex.ofReal_pow,ch'.real,v]
      rw [eq,Complex.ofReal_re]
  have power (j : Fin 3) (n : ℕ) : (∑ i,(τ i (x j.succ)).re^n)=∑ l : Fin 3,(x l.succ).re^n := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,allreal,val]
    exact F.conjugate_reciprocal_powers K gen σ τ lift j n
  have colr : (∑ j : Fin 3,(x j.succ).re)=1-p := by
    simpa only [x,H,p,Complex.re_sum,Complex.sub_re,Complex.one_re] using congrArg Complex.re col
  have half (j i) : a j i=(τ i (x j)).re/2 := by
    change (τ i ((2*H j)⁻¹)).re=_
    rw [mul_inv_rev,←div_eq_mul_inv,map_div₀,map_ofNat,Complex.div_ofNat_re]
  have atUnit : (∑ i,a 0 i)=3*p/2 ∧ (∑ i,a 0 i^2)=3*p^2/4 := by
    simp only [half,fixed,←show (x 0).re=p from rfl,Fin.sum_univ_three]
    constructor <;> ring
  have atCubic (j : Fin 3) : (∑ i,a j.succ i)=(1-p)/2 ∧ (∑ i,a j.succ i^2)=t/4 := by
    constructor
    · simp only [half,←Finset.sum_div]
      rw [show (∑ i,(τ i (x j.succ)).re)=_ from (by simpa only [pow_one] using power j 1),colr]
    · simp only [half,div_pow,←Finset.sum_div,power]
      norm_num [t]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun j => (x j).re^2),atUnit.1,atUnit.2]
  simp only [fun j => (atCubic j).1,fun j => (atCubic j).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 2*(3*p^2/4-(3*p/2)^2/3+(3*p/2)/6+3*(t/4-((1-p)/2)^2/3+((1-p)/2)/6))=
    (3/2)*(p^2+t)+p-2*p^2
  ring

end CatLib.RankFour.Parameters

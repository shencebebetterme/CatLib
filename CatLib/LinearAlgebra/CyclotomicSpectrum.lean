/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:13:01 +08:00
-/
module

public import CatLib.LinearAlgebra.SpectralOutliers
public import CatLib.NumberTheory.CyclotomicOutliers.Finiteness

/-! # Cyclotomic squared eigenvalues for graphs with few branching vertices -/

@[expose] public section
noncomputable section
namespace CatLib.SpectralOutliers
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open CyclotomicMean
variable {I : Type*} [Fintype I] {A : Matrix I I ℝ} {r : ℝ} {v : I → ℝ}

/-- An integral nonnegative matrix is fixed by rational automorphisms. -/
def NaturalEntries (A : Matrix I I ℝ) : Prop := ∀ i j, ∃ n : ℕ, A i j = n

omit [Fintype I] in
theorem NaturalEntries.nonneg (h : NaturalEntries A) (i j : I) : 0 ≤ A i j := by
  obtain ⟨n,hn⟩ := h i j
  rw [hn]
  positivity

/-- All rational conjugates still occur in the real spectrum. -/
theorem conjugate (nat : NaturalEntries A) (symm : A.IsSymm)
    (nv : v ≠ 0) (ev : A *ᵥ v = r • v) (σ : Aut) :
    ∃ (t : ℝ) (w : I → ℝ), w ≠ 0 ∧ A *ᵥ w = t • w ∧ (t : ℂ) = σ (r : ℂ) := by
  let w (i : I) := σ (v i : ℂ)
  have nw : w ≠ 0 := by
    intro h
    exact nv (funext fun i => Complex.ofReal_eq_zero.mp
      ((map_eq_zero_iff σ σ.injective).mp (congrFun h i)))
  have e : A.map Complex.ofReal *ᵥ w = σ (r : ℂ) • w := by
    have fix (i j : I) : σ (A i j : ℂ) = A i j := by
      obtain ⟨n,hn⟩ := nat i j
      simp [hn]
    ext i : 1
    have q := congrArg (fun y : ℝ => σ (y : ℂ)) (congrFun ev i)
    simpa only [mulVec,dotProduct,Complex.ofReal_sum,map_sum,Complex.ofReal_mul,
      map_mul,fix,Pi.smul_apply,smul_eq_mul,Matrix.map_apply,w] using q
  obtain ⟨x,nx,hx,eq⟩ := real_vector symm nw e
  exact ⟨_,x,nx,hx,eq⟩

theorem conjugate_square (nat : NaturalEntries A) (symm : A.IsSymm)
    (nv : v ≠ 0) (ev : A *ᵥ v = r • v) (σ : Aut) :
    ∃ (t : ℝ) (w : I → ℝ), w ≠ 0 ∧ A *ᵥ w = t • w ∧
      (t : ℂ) ^ 2 = σ ((r : ℂ) ^ 2) ∧ ‖σ ((r : ℂ) ^ 2)‖ = t ^ 2 := by
  obtain ⟨t,w,nw,h,e⟩ := conjugate nat symm nv ev σ
  refine ⟨t,w,nw,h,by rw [map_pow,e],?_⟩
  rw [map_pow,← e,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Only two exceptional eigenvalues per exceptional row can occur among
the rational conjugates of a squared eigenvalue. -/
theorem outliers_le (nat : NaturalEntries A) (symm : A.IsSymm)
    (nv : v ≠ 0) (ev : A *ᵥ v = r • v) (s : Finset I)
    {b : ℝ} (hb : 0 ≤ b) (rows : ∀ i ∉ s, ∑ j, A i j ≤ b)
    (int : IsIntegral ℤ ((r : ℂ) ^ 2)) :
    (outliers (b ^ 2) ((r : ℂ) ^ 2)).card ≤ 2 * s.card := by
  let T := outliers (b ^ 2) ((r : ℂ) ^ 2)
  have aux (i : T) : ∃ (t : ℝ) (w : I → ℝ), w ≠ 0 ∧ A *ᵥ w = t • w ∧
      (t : ℂ) ^ 2 = i.val ∧ b ^ 2 < t ^ 2 := by
    obtain ⟨mem,gt⟩ := mem_filter.mp i.property
    obtain ⟨σ,hσ⟩ := (mem_orbit int).mp mem
    obtain ⟨t,w,nw,e,v,n⟩ := conjugate_square nat symm nv ev σ
    rw [← hσ,n] at gt
    exact show ∃ (t : ℝ) (w : I → ℝ), w ≠ 0 ∧ A *ᵥ w = t • w ∧
      (t : ℂ) ^ 2 = i.val ∧ b ^ 2 < t ^ 2 from ⟨t,w,nw,e,v.trans hσ,gt⟩
  choose t w nw e val big using aux
  have inj : Function.Injective t := by
    intro i j h
    exact Subtype.ext (by rw [← val i,← val j,h])
  simpa only [Fintype.card_coe] using card_le symm nat.nonneg s hb rows t w inj e nw big

/-- For a uniform row bound and at most K rows above b, there are only
finitely many cyclotomic squared eigenvalues above b², in all sizes. -/
theorem finite_squares {b : ℝ} (hb : 0 < b) (B : ℝ) (K : ℕ) :
    ∃ S : Set ℂ, S.Finite ∧
    ∀ {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ), NaturalEntries P → P.IsSymm →
    (∀ i, ∑ j, P i j ≤ B) → ∀ s : Finset ι, s.card ≤ K → (∀ i ∉ s, ∑ j, P i j ≤ b) →
    ∀ (t : ℝ) (u : ι → ℝ), u ≠ 0 → P *ᵥ u = t • u → b ^ 2 < t ^ 2 →
    IsCyclotomicInteger ((t : ℂ) ^ 2) → (t : ℂ) ^ 2 ∈ S := by
  refine ⟨_,finite_outliers (sq_pos_of_pos hb) (B := B ^ 2) (2 * K),?_⟩
  intro ι _ P nat symm bd s k rows t u nu e gt cyclo
  have int := (isCyclotomicInteger_iff_integral_and_field.mp cyclo).1
  refine ⟨cyclo,fun σ => ?_,(outliers_le nat symm nu e s hb.le rows int).trans (by omega),?_⟩
  · obtain ⟨a,w,nw,eq,_,hn⟩ := conjugate_square nat symm nu e σ
    rw [hn,← sq_abs]
    have le : |a| ≤ B := by
      obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by by_contra! h; exact nw (funext h)
      let : Nonempty ι := ⟨i⟩
      obtain ⟨j,_,max⟩ := exists_max_image univ (fun j => |w j|) univ_nonempty
      apply le_of_mul_le_mul_right _ ((abs_pos.mpr hi).trans_le (max i (mem_univ i)))
      rw [← abs_mul,← show (P *ᵥ w) j = a * w j from congrFun eq j]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (bd j) (abs_nonneg _))
      rw [sum_mul]
      exact sum_le_sum fun l _ => by
        rw [abs_mul,abs_of_nonneg (nat.nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (max l (mem_univ _)) (nat.nonneg _ _)
    exact pow_le_pow_left₀ (abs_nonneg _) le 2
  · simpa only [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using gt

end CatLib.SpectralOutliers

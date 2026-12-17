/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:09:12 +08:00
-/
module

public import CatLib.NumberTheory.TwistPower
public import Mathlib.Analysis.Complex.Basic

/-! # Positive trigonometric polynomials on a twist measure

Proposition 4.1 and the two polynomials of Corollary 4.4 of
Dong–Palcoux–Plessis, hexagon:2611.00645v2.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- A nonnegative trigonometric polynomial bounds the weight at any chosen
twist. The subset `U` may contain any selection of the indices at that twist. -/
theorem polynomial_twist_bound {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (positive : ∀ i, 0≤w i) (unit : ∀ i, ‖z i‖=1) (ζ : ℂ) (hζ : ‖ζ‖=1)
    (U : Finset ι) (same : ∀ i∈U, z i=ζ) {n : ℕ} (a : ℝ) (c : Fin n → ℂ)
    (P : ℂ → ℝ) (formula : ∀ x, P x=a+2*∑ j,(c j*x^(j.val+1)).re)
    (nonneg : ∀ x, ‖x‖=1 → 0≤P x) :
    P 1*(∑ i∈U,w i) ≤ a*(∑ i,w i)+2*∑ j,
      (c j * ζ⁻¹^(j.val+1) * ∑ i,(w i:ℂ)*z i^(j.val+1)).re := by
  classical
  have nz : ζ≠0 := fun h => by simp [h] at hζ
  calc
    P 1*(∑ i∈U,w i) = ∑ i∈U,w i*P (ζ⁻¹*z i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i hi => by rw [same i hi,inv_mul_cancel₀ nz,mul_comm])
    _ ≤ ∑ i,w i*P (ζ⁻¹*z i) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun i _ _ => mul_nonneg (positive i) (nonneg _ (by simp [hζ,unit])))
    _ = _ := by
      let b (i : ι) (j : Fin n) := w i*(c j*(ζ⁻¹*z i)^(j.val+1)).re
      have inner (i : ι) : w i*P (ζ⁻¹*z i)=a*w i+2*∑ j,b i j := by
        rw [formula]; simp only [b,←Finset.mul_sum]; ring
      simp only [inner,Finset.sum_add_distrib,←Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      have eq : c j*ζ⁻¹^(j.val+1)*((w i:ℂ)*z i^(j.val+1))=(w i:ℂ)*(c j*(ζ⁻¹*z i)^(j.val+1)) := by rw [mul_pow]; ring
      rw [eq]
      simp only [b,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- The two nonnegative quartics used to bound the integer combination of
the second, third and fourth indicators. -/
theorem fourth_twist_bounds {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (positive : ∀ i,0≤w i) (unit : ∀ i,‖z i‖=1) (U : Finset ι) (one : ∀ i∈U,z i=1) :
    let m (k : ℕ) := ∑ i,w i*(z i^k).re
    32*(∑ i∈U,w i) ≤ 7*(∑ i,w i)+12*m 1+8*m 2+4*m 3+m 4 ∧
    m 2+6*m 3+9*m 4 ≤ 10*(∑ i,w i)+6*m 1 := by
  classical
  let f (x : ℂ) := 7+12*x.re+8*(x^2).re+4*(x^3).re+(x^4).re
  let g (x : ℂ) := 10+6*x.re-(x^2).re-6*(x^3).re-9*(x^4).re
  have kernels (x : ℂ) (u : ‖x‖=1) : 0≤f x ∧ 0≤g x := by
    have cu := cosinePower_re x (by rw [Complex.normSq_eq_norm_sq,u,one_pow])
    have a := (Complex.abs_re_le_norm x).trans_eq u
    have sq := (sq_le_one_iff_abs_le_one _).mpr a
    dsimp only [f,g]
    rw [←cu 2,←cu 3,←cu 4]
    simp only [cosinePower]
    constructor
    · nlinarith only [sq_nonneg (x.re*(1+x.re))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr sq) (sq_nonneg (1+6*x.re))]
  have h : 32*(∑ i∈U,w i) ≤ ∑ i,w i*f (z i) := by
    calc 32*(∑ i∈U,w i)=∑ i∈U,w i*f (z i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i hi => by rw [one i hi]; norm_num [f]; ring
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
           (fun i _ _ => mul_nonneg (positive i) (kernels _ (unit i)).1)
  have h' := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_nonneg (positive i) (kernels _ (unit i)).2)
  have distribute (c : ℝ) (v : ι → ℝ) : (∑ i,w i*(c*v i))=c*∑ i,w i*v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [f,g,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,distribute,←Finset.sum_mul] at h h'
  dsimp only
  simp only [pow_one]
  constructor <;> linarith only [h,h']

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:38:05 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Projection of a finite twist measure onto roots of bounded order -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical

/-- Averaging a progression of Fourier moments over a common period retains
exactly the atoms whose `m`th power is one. This works for real-part moments
and arbitrary finite root-of-unity support. -/
theorem twist_moment_projection {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (torsion : ∀ i, IsOfFinOrder (z i)) (m k : ℕ) (v : ℝ)
    (mom : ∀ j : ℕ, ∑ i, w i*(z i^(k+m*j)).re = v) :
    (∑ i, if z i^m=1 then w i*(z i^k).re else 0) = v := by
  classical
  choose d hd power using fun i => isOfFinOrder_iff_pow_eq_one.mp (torsion i)
  let N := ∏ i, d i
  have pos : 0 < N := Finset.prod_pos (fun i _ => hd i)
  have period (i : ι) : z i ^ N = 1 := by
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    change z i ^ (∏ j, d j)=1
    rw [hb,pow_mul,power,one_pow]
  have geom (i : ι) : (∑ j ∈ Finset.range N, (z i^m)^j) = if z i^m=1 then (N:ℂ) else 0 := by
    by_cases eq : z i^m=1
    · simp [eq]
    · rw [ite_eq_right eq]
      apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr eq)
      rw [geom_sum_mul,pow_right_comm,period,one_pow,sub_self]
  have single (i : ι) : (∑ j ∈ Finset.range N, (z i^(k+m*j)).re) =
      (N:ℝ)*(if z i^m=1 then (z i^k).re else 0) := by
    rw [←Complex.re_sum]
    simp_rw [pow_add,pow_mul]
    rw [←Finset.mul_sum,geom]
    split <;> simp [Complex.mul_re,mul_comm]
  apply mul_left_cancel₀ (show (N:ℝ)≠0 by exact_mod_cast pos.ne')
  calc
    _ = ∑ j ∈ Finset.range N, ∑ i, w i*(z i^(k+m*j)).re := by
      rw [Finset.mul_sum,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.mul_sum,single]
      split <;> ring
    _ = _ := by simp [mom]

/-- Restriction to the fortieth roots retains every moment whose order
is divisible by neither five nor eight. The atoms at both signs are
unchanged, and the total mass can only decrease. -/
theorem project_forty_twists {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (positive : ∀ i, 0≤w i) (torsion : ∀ i, IsOfFinOrder (z i))
    (mom : ∀ k : ℕ, 0<k → ¬5∣k → ¬8∣k →
      (∑ i, w i*(z i^k).re) = if Even k then 1 else 1/2) :
    ∃ W : ι → ℝ, ∃ Z : ι → ℂ, (∀ i, 0≤W i) ∧ (∀ i, Z i^40=1) ∧
      (∑ i, W i) ≤ (∑ i, w i) ∧
      (∑ i, if Z i=1 then W i else 0) = (∑ i, if z i=1 then w i else 0) ∧
      (∑ i, if Z i = -1 then W i else 0) = (∑ i, if z i = -1 then w i else 0) ∧
      ∀ k : ℕ, 0<k → ¬5∣k → ¬8∣k →
        (∑ i, W i*(Z i^k).re) = if Even k then 1 else 1/2 := by
  classical
  let W (i : ι) := if z i^40=1 then w i else 0
  let Z (i : ι) := if z i^40=1 then z i else 1
  have atom (x : ℂ) (hx : x^40=1) : (∑ i, if Z i=x then W i else 0) = ∑ i, if z i=x then w i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases keep : z i^40=1
    · simp [Z,W,keep]
    · have ne : z i≠x := fun eq => keep (eq ▸ hx)
      simp [Z,W,keep,ne]
  refine ⟨W,Z,fun i => by simp only [W]; split <;> simp [positive],fun i => by
    by_cases keep : z i^40=1 <;> simp [Z,keep],?_,atom 1 (by norm_num),atom (-1) (by norm_num),?_⟩
  · exact Finset.sum_le_sum (fun i _ => by simp only [W]; split <;> simp [positive])
  · intro k pos five eight
    have h := twist_moment_projection w z torsion 40 k (if Even k then 1 else 1/2) fun j => by
      rw [mom (k+40*j) (by omega) (by omega) (by omega)]
      simp [Nat.even_add,show Even 40 from ⟨20,rfl⟩]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans h
    by_cases keep : z i^40=1 <;> simp [Z,W,keep]

end CatLib

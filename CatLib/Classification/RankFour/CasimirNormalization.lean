/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:38:02 +08:00
-/
module

public import CatLib.Classification.RankFour.CasimirMomentBridge
public import CatLib.FusionRing.Dimension.CasimirReciprocalTrace

/-! # Normalization of the rank-four reciprocal codegrees -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open Matrix Polynomial CatLib.CasimirSignBlocks
open scoped Matrix Polynomial Classical

/-- In any associative self-dual rank-four tensor, including a signed
tensor, the four reciprocal Casimir roots sum to one. -/
theorem Parameters.casimir_reciprocals (p : Parameters) (assoc : Associative p.tensor)
    (r : Fin 4 → ℂ) (nz : ∀ i, r i ≠ 0)
    (roots : tensorCasimirPolynomial p.tensor = ∏ i, (X-C (r i))) : ∑ i, (r i)⁻¹ = 1 := by
  let t := p.tensor
  let A (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of (fun i j => (t k i j : ℂ))
  have first (i j k : Fin 4) : t i j k = t j i k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have sym (i : Fin 4) : (A i)ᵀ = A i := by
    ext j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have row (i j : Fin 4) : A i 0 j = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [A,t,Parameters.tensor,selfDualTable,Matrix.cons_val]
  have comm (i j : Fin 4) : Commute (A i) (A j) := by
    change A i * A j = A j * A i
    ext l k
    simp only [Matrix.mul_apply,A,Matrix.of_apply]
    have a := assoc i l j k
    change (∑ h, t i l h*t h j k) = ∑ h, t l j h*t i h k at a
    have h : (∑ w, t i l w*t j w k) = ∑ w, t j l w*t i w k := by
      calc
        _ = ∑ w, t i l w*t w j k := Finset.sum_congr rfl fun w _ => congrArg (t i l w * ·) (first j w k)
        _ = ∑ w, t l j w*t i w k := a
        _ = _ := Finset.sum_congr rfl fun w _ => congrArg (· * t i w k) (first l j w)
    exact_mod_cast h
  have ⟨h0,ratio⟩ := quotient_coeff_one_roots r nz
  rw [← roots] at h0 ratio
  have linear := casimir_coeff_one A 0 row sym comm h0
  change (tensorCasimirPolynomial p.tensor).coeff 1 = -(tensorCasimirPolynomial p.tensor).coeff 0 at linear
  rw [linear,neg_div,div_self h0] at ratio
  exact (neg_inj.mp ratio).symm

theorem reciprocal_sum_of_real_roots (t : SignedTensor)
    (read : (Parameters.read t).tensor = t) (assoc : Associative t)
    (r : Fin 4 → ℝ) (pos : ∀ i, 0 < r i)
    (roots : tensorCasimirPolynomial t = ∏ i, (X-C (r i : ℂ))) :
    ∑ i, 1/r i = 1 := by
  have n := (Parameters.read t).casimir_reciprocals (read ▸ assoc) (fun i => (r i : ℂ))
    (fun i => by exact_mod_cast (pos i).ne') (by rwa [read])
  simp only [one_div]
  exact_mod_cast n

end CatLib.RankFour

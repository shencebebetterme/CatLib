/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:08:41 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairCharacters
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Reciprocal codegree identity in the quadratic dual-pair branch

The two distinct real rows and the real part of the conjugate pair are
orthogonal. Expanding the squared norm of the unit coordinate in this
basis gives the reciprocal relation with the nonreal codegree counted twice.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open Matrix

/-- Dual-invariant characters are orthogonal with weights (1,1,2). -/
theorem dualPair_real_orthogonal {F : Type*} [Field F] [CharZero F] {a b c d e f : ℤ} {v w v' w' : F}
    (r : ∀ i j : Fin 4, ![1,v,w,w] i * ![1,v,w,w] j =
      ∑ k, (dualPairTable a b c d e f i j k : F) * ![1,v,w,w] k)
    (r' : ∀ i j : Fin 4, ![1,v',w',w'] i * ![1,v',w',w'] j =
      ∑ k, (dualPairTable a b c d e f i j k : F) * ![1,v',w',w'] k)
    (ne : v ≠ v' ∨ w ≠ w') : 1+v*v'+2*w*w' = 0 := by
  have yy := r 1 1
  have yx := r 1 2
  have xx := r 2 2
  have xz := r 2 3
  have yy' := r' 1 1
  have yx' := r' 1 2
  have xx' := r' 2 2
  have xz' := r' 2 3
  norm_num [dualPairTable,Matrix.cons_val,Fin.sum_univ_four] at yy yx xx xz yy' yx' xx' xz'
  rcases ne with nv|nw
  · apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr nv)
    linear_combination v'*yy-v*yy'+2*w'*yx-2*w*yx'
  · apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr nw)
    linear_combination v'*yx-v*yx'+w'*(xx+xz)-w*(xx'+xz')


/-- Every dual-invariant complex row is real. In particular this holds for
all its Galois conjugates, including those of a signed table. -/
theorem dualPair_row_real {a b c d e f : ℤ} {v w : ℂ}
    (r : ∀ i j : Fin 4, ![1,v,w,w] i * ![1,v,w,w] j =
      ∑ k, (dualPairTable a b c d e f i j k : ℂ) * ![1,v,w,w] k) :
    star v = v ∧ star w = w := by
  have hrow (i j : Fin 4) : ![1,star v,star w,star w] i * ![1,star v,star w,star w] j =
      ∑ k, (dualPairTable a b c d e f i j k : ℂ) * ![1,star v,star w,star w] k := by
    have eq := congrArg (starRingEnd ℂ) (r i j)
    have real (i j k : Fin 4) : star (dualPairTable (a:ℂ) b c d e f i j k) =
        dualPairTable (a:ℂ) b c d e f i j k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dualPairTable,Matrix.cons_val]
    have vals (i : Fin 4) : star ((![1,v,w,w] : Fin 4 → ℂ) i) = ![1,star v,star w,star w] i := by
      fin_cases i <;> simp [Matrix.cons_val]
    simpa only [map_mul,map_sum,starRingEnd_apply,real,vals] using eq
  by_contra! h
  have ne : v ≠ star v ∨ w ≠ star w := by by_contra! q; exact h q.1.symm q.2.symm
  have o := dualPair_real_orthogonal r hrow ne
  have eq : (1:ℂ) + (Complex.normSq v : ℂ) + 2*(Complex.normSq w : ℂ) = 0 := by
    simpa only [mul_assoc,starRingEnd_apply,← Complex.mul_conj] using o
  have eqR := congrArg Complex.re eq
  norm_num at eqR
  linarith only [eqR,Complex.normSq_nonneg v,Complex.normSq_nonneg w]

/-- Parseval on the three real coordinate columns gives one copy of each real
codegree and two copies of the nonreal codegree. -/
theorem dualPair_reciprocal {v w v' w' t A : ℝ}
    (orth : 1+v*v'+2*w*w'=0) (p : 1+t*v+A*w=0) (q : 1+t*v'+A*w'=0) :
    1/(1+v^2+2*w^2) + 1/(1+v'^2+2*w'^2) + 2/(2+A^2+2*t^2) = 1 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1,v,w],![1,v',w'],![1,t,A/2]]
  let W : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1,1,2]
  let d : Fin 3 → ℝ := ![1+v^2+2*w^2,1+v'^2+2*w'^2,1+t^2+A^2/2]
  have gram : R*W*R.transpose = diagonal d := by
    ext i j
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      norm_num [R,d,Matrix.cons_val] <;> nlinarith only [orth,p,q]
  have nz (i : Fin 3) : d i ≠ 0 := by fin_cases i <;> dsimp [d] <;> positivity
  let Q := W*R.transpose*diagonal (fun i => (d i)⁻¹)
  have rightInv : R*Q = 1 := by
    dsimp only [Q]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gram, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases eq : i = j
    · subst j; simp [nz]
    · simp [Matrix.diagonal,eq]
  have leftInv : Q*R = 1 := mul_eq_one_comm.mp rightInv
  have row := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) leftInv
  change (Q*R) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 at row
  simp only [Q,W,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.transpose_apply,Fin.sum_univ_three] at row
  norm_num [R,d,Matrix.cons_val] at row
  rw [show (2:ℝ)/(2+A^2+2*t^2) = (1+t^2+A^2/2)⁻¹ by
    field_simp [show (2+A^2+2*t^2) ≠ 0 by positivity,show 1+t^2+A^2/2 ≠ 0 by positivity]; ring]
  simpa only [one_div] using row

end CatLib.RankFour

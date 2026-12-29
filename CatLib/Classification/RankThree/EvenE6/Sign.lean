/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:59:37 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Involutions

/-! # The commutation sign from a six-dimensional trace

The pentagon on `y,x,x,x` conjugates the sum of a transposition and
`F ⊗ F` to the sum of two scalars and two copies of `F`. Taking traces
rules out the commuting case directly. This bypasses the separate
Jordan-form cases in Hagge and Hong, §4.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open FusionMultiplicity Matrix
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Coordinates

private def rightPaths : Fin 6 ≃ rules.RightPath 2 2 2 2 where
  toFun i := ⟨path i, (by decide +kernel : ∀ j, rules.rightValid 2 2 2 2 (path j)) i⟩
  invFun q := pos q.1
  left_inv := by change ∀ i, pos (path i) = i; decide +kernel
  right_inv := by
    rintro ⟨⟨a,i,j⟩,h⟩
    apply Subtype.ext
    exact (show ∀ (a : Label) (i j : Slot), rules.rightValid 2 2 2 2 (a,i,j) →
      path (pos (a,i,j)) = (a,i,j) by decide +kernel) a i j h

/-- Restrict row orthogonality to the six active paths. -/
theorem M_unit (R : Solution) : IsUnit (coordinates R).M := by
  let q : Fin 6 → rules.LeftPath 2 2 2 2 :=
    fun i => ⟨path i, (by decide +kernel : ∀ j, rules.leftValid 2 2 2 2 (path j)) i⟩
  have iq : Function.Injective q := by
    intro i j h
    have e : path i = path j := congrArg (fun y : rules.LeftPath 2 2 2 2 => y.1) h
    exact rightPaths.injective (Subtype.ext e)
  refine IsUnit.of_mul_eq_one (of fun i j => R.invFMatrix 2 2 2 2 (rightPaths i) (q j)) ?_
  ext i j
  have w := congrFun (congrFun (R.fMatrix_mul_invFMatrix 2 2 2 2) (q i)) (q j)
  rw [Matrix.mul_apply,← rightPaths.sum_comp,Matrix.one_apply] at w
  simp only [iq.eq_iff] at w
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact w

variable (s : Coordinates)

private def kroneckerRow (a b : Slot) (j : Fin 6) : ℂ :=
  s.F a 0 * s.F b 0 * s.M 2 j + (s.F a 0 * s.F b 1 * s.M 3 j +
    (s.F a 1 * s.F b 0 * s.M 4 j + (s.F a 1 * s.F b 1 * s.M 5 j + 0)))

private def leftSide (i j : Fin 6) : ℂ :=
  ![s.yxx₀ * s.yyx * s.M 1 j + 0,s.yxx₁ * 1 * s.M 0 j + 0,
    kroneckerRow s 0 0 j,kroneckerRow s 0 1 j,kroneckerRow s 1 0 j,kroneckerRow s 1 1 j] i

private def rightSide (i j : Fin 6) : ℂ :=
  ![s.M i 0 * 1 * 1 + 0,s.M i 1 * s.yxy * 1 + 0,
    s.M i 2 * s.F 0 0 * 1 + (s.M i 3 * s.F 1 0 * 1 + 0),
    s.M i 2 * s.F 0 1 * 1 + (s.M i 3 * s.F 1 1 * 1 + 0),
    s.M i 4 * s.F 0 0 * 1 + (s.M i 5 * s.F 1 0 * 1 + 0),
    s.M i 4 * s.F 0 1 * 1 + (s.M i 5 * s.F 1 1 * 1 + 0)] j

private def tensorSide : Six := !![
  0,1,0,0,0,0; 1,0,0,0,0,0;
  0,0,s.F 0 0*s.F 0 0,s.F 0 0*s.F 0 1,s.F 0 1*s.F 0 0,s.F 0 1*s.F 0 1;
  0,0,s.F 0 0*s.F 1 0,s.F 0 0*s.F 1 1,s.F 0 1*s.F 1 0,s.F 0 1*s.F 1 1;
  0,0,s.F 1 0*s.F 0 0,s.F 1 0*s.F 0 1,s.F 1 1*s.F 0 0,s.F 1 1*s.F 0 1;
  0,0,s.F 1 0*s.F 1 0,s.F 1 0*s.F 1 1,s.F 1 1*s.F 1 0,s.F 1 1*s.F 1 1]

private def sumSide : Six := !![
  1,0,0,0,0,0; 0,s.yxy,0,0,0,0;
  0,0,s.F 0 0,s.F 0 1,0,0; 0,0,s.F 1 0,s.F 1 1,0,0;
  0,0,0,0,s.F 0 0,s.F 0 1; 0,0,0,0,s.F 1 0,s.F 1 1]

variable {s}

private theorem sides (P : s.Pentagon) (i j : Fin 6) : leftSide s i j = rightSide s i j := by
  have v := P 1 2 2 2 2 2 (path i).1 (path j).1 2 0 (path i).2.1 (path i).2.2
    (path j).2.1 (path j).2.2 0
  fin_cases i <;> fin_cases j <;> exact v

private theorem intertwines (P : s.Pentagon) (h : s.Scalars) :
    tensorSide s * s.M = s.M * sumSide s := by
  ext i j
  refine Eq.trans ?_ ((sides P i j).trans ?_)
  · fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_six,tensorSide,leftSide,kroneckerRow,
      h.yxx₀,h.yyx,h.yxx₁,add_assoc]
  · fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_six,sumSide,rightSide]

private theorem trace_equation (P : s.Pentagon) (h : s.Scalars) (m : IsUnit s.M) :
    s.F.trace ^ 2 = 1 + s.yxy + 2 * s.F.trace := by
  have t : (tensorSide s).trace = (sumSide s).trace := by
    have q := intertwines P h
    obtain ⟨M,e⟩ := m
    rw [← e] at q
    calc
      _ = (M.inv * (tensorSide s * M.val)).trace := by
        rw [Matrix.trace_mul_comm,Matrix.mul_assoc,M.val_inv,Matrix.mul_one]
      _ = _ := by rw [q,← Matrix.mul_assoc,M.inv_val,Matrix.one_mul]
  simp [Matrix.trace,Fin.sum_univ_six,tensorSide,sumSide] at t
  rw [Matrix.trace_fin_two]
  linear_combination t

/-- Trace and determinant of an involution cannot satisfy the commuting
case of the six-dimensional trace equation. -/
theorem Pentagon.sign (P : s.Pentagon) (h : s.Scalars) (m : IsUnit s.M) : s.yxy = -1 := by
  refine (eq_or_eq_neg_of_sq_eq_sq _ 1 (by simpa using h.sq)).resolve_left ?_
  intro g
  have t := trace_equation P h m
  rw [g] at t
  have d : s.F.det ^ 2 = 1 := by rw [pow_two,← Matrix.det_mul,P.F_sq h,Matrix.det_one]
  have z : s.F.trace ^ 2 = 2 + 2 * s.F.det := by
    have r := congrArg Matrix.trace (P.F_sq h)
    simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at r
    rw [Matrix.trace_fin_two,Matrix.det_fin_two]
    linear_combination r
  have w : s.F.trace = s.F.det := by linear_combination (z - t) / 2
  rw [w,d] at t
  have a : s.F.det = -1/2 := by linear_combination -t / 2
  rw [a] at d
  norm_num at d

end Coordinates
end CatLib.EvenE6

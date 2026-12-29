/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:19:15 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Cube
import Mathlib.Tactic

/-! # Solving the level-six pentagons

The vacuum channel is nonzero by rigidity. Cancelling it fixes the
products of the scalar blocks. Orthogonality in the two-dimensional block
then removes the apparent cubic ambiguity in these scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix

/-- The normal form depends only on the vacuum entry. -/
structure Solution (A B T R X L U V M W J D E H Z : ℂ) : Prop where
  quadratic : (X + 1)^2 = 2
  a : A = 1
  b : B = -1
  t : T = 1
  r : R = -1
  l : L = X
  u : U = (1 - X) / 2
  v : V = -(1 + X) / 2
  m : M = -X
  w : W = (1 + X) / 2
  j : J = (X - 1) / 2
  d : D = -(1 + X) / 2
  e : E = -(1 + X) / 2
  h : H = -(1 + X) / 2
  z : Z = (1 + X) / 2

set_option maxHeartbeats 1000000 in
theorem Equations.solve {A B T R X L U V M W J D E H Z : ℂ}
    (s : Equations A B T R X L U V M W J D E H Z) :
    Solution A B T R X L U V M W J D E H Z := by
  have lt := s.p222220220
  have mr := s.p222230231
  have nzL := left_ne_zero_of_mul (lt ▸ s.vacuum : L * T ≠ 0)
  have nzR := right_ne_zero_of_mul (mr ▸ s.vacuum : A * M * R ≠ 0)
  have t : T^3 = 1 := by
    apply mul_right_cancel₀ s.vacuum
    linear_combination -lt - T * s.p222222020
  have b : B * R^3 = 1 := by
    apply mul_right_cancel₀ s.vacuum
    linear_combination -mr - A * R * s.p222233131 - B * R^3 * X * s.square
  have ze : Z = R * E := by
    apply mul_right_cancel₀ nzL
    linear_combination s.p222232331
  have he := mul_left_cancel₀ nzR (s.p222233123.symm.trans ze)
  have vd : V * D = E^2 := by
    rw [s.p222222033, ← mul_assoc, mul_comm V, ← s.p222222032, sq]
  have e : 2 * E^2 = 1 := by
    have s₀ := s.p222220223
    rw [vd,he] at s₀
    linear_combination -s₀
  have nzE : E ≠ 0 := by
    rintro rfl
    norm_num at e
  have vr : V + R * E = 0 := by
    apply mul_right_cancel₀ nzE
    have s₀ := s.p222220233
    rw [he,ze] at s₀
    linear_combination -s₀
  have rt : R * T = -1 := by
    apply mul_right_cancel₀ nzE
    linear_combination T * vr + s.p222222032
  have r₃ : R^3 = -1 := by
    have v := congrArg (fun z : ℂ => z^3) rt
    simp only [mul_pow,t,mul_one] at v
    norm_num at v
    exact v
  have b₀ : B = -1 := by rw [r₃] at b; linear_combination -b
  have a₀ : A = 1 := by rw [← s.mixed,b₀]; norm_num
  rw [a₀,one_mul] at mr
  have x : (X + 1)^2 = 2 := by
    linear_combination -s.p222200202 + lt + mr
  have jj : X + J^2 = 1/2 := by
    have s₀ := s.p222230232
    rw [a₀,mul_comm D,vd] at s₀
    linear_combination -s₀ - e/2
  have nzJ : J ≠ 0 := by
    intro hj
    rw [hj,zero_pow (by decide : 2 ≠ 0),add_zero] at jj
    rw [jj] at x
    norm_num at x
  have r₀ : R = -1 := by
    apply mul_right_cancel₀ nzJ
    have s₀ := s.p222233132
    rw [a₀,b₀] at s₀
    linear_combination s₀
  have t₀ : T = 1 := by rw [r₀] at rt; linear_combination -rt
  rw [t₀,mul_one] at lt
  rw [r₀,mul_neg_one] at mr
  have ve : V = E := by rw [s.p222222032,t₀,one_mul]
  have j : J = X + E := by
    have s₀ := s.p222200232
    rw [t₀,r₀,ve] at s₀
    linear_combination s₀
  have e₀ : E = -(1 + X)/2 := by
    apply mul_left_cancel₀ s.vacuum
    rw [j] at jj
    linear_combination jj/2 - e/4
  have w : W = (1 + X)/2 := by
    have s₀ := s.p222233122
    rw [he,r₀,a₀] at s₀
    linear_combination s₀ - e₀
  have u : U = (1 - X)/2 := by
    have s₀ := s.p222200222
    rw [t₀,r₀,w] at s₀
    linear_combination -s₀
  refine ⟨x,a₀,b₀,t₀,r₀,lt.symm,u,ve.trans e₀,?_,w,?_,?_,e₀,he.trans e₀,?_⟩
  · exact (neg_eq_iff_eq_neg.mp mr.symm)
  · linear_combination j + e₀
  · rw [s.p222222033,t₀,one_mul,e₀]
  · rw [ze,r₀,e₀]; ring

theorem Admissible.solution {F : Symbol} (h : Admissible F) (p : Pivots F) :
    Solution (F 2 1 3 3 3 2) (F 2 3 1 3 2 2) (F 2 2 2 0 2 2) (F 2 2 2 1 3 3) (F 2 2 2 2 0 0)
    (F 2 2 2 2 2 0) (F 2 2 2 2 2 2) (F 2 2 2 2 2 3) (F 2 2 2 2 3 0) (F 2 2 2 2 3 2)
    (F 2 2 2 2 3 3) (F 2 2 2 3 2 2) (F 2 2 2 3 2 3) (F 2 2 2 3 3 2) (F 2 2 2 3 3 3) :=
  (equations h p).solve

end CatLib.RankFour.AdjointSix

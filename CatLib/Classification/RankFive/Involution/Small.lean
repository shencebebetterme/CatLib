/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:44:04 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Norm

/-!
# Small integral rows and divisibility in the dimension lattice

The integral row has opposite signs on the two noninvertible orbits
unless it vanishes on the moving pair. When the fixed dimension is
integral-linear in the moving one, the codegree of this row divides
both integral coordinates of the global dimension. This supplies the
small-parameter restrictions in S. Palcoux, *Grothendieck rings of
complex fusion categories: rank 5*, hexagon:2611.00986v3, §10, pp. 19–20.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit.Orbit
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {o : InvolutionOrbit C} (q : Orbit o)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

theorem signs :
    (0 ≤ q.u ∧ q.v < 0) ∨ (q.u < 0 ∧ 0 < q.v) := by
  have w : 1 < o.w := o.moving_large
  have z : 1 < o.z := o.fixed_large
  rcases le_or_gt 0 q.u with h|h
  · left
    refine ⟨h,?_⟩
    by_contra! n
    have a : (0 : ℝ) ≤ q.u := by exact_mod_cast h
    have b : (0 : ℝ) ≤ q.v := by exact_mod_cast n
    nlinarith [q.orth]
  · right
    refine ⟨h,?_⟩
    by_contra! n
    have a : (q.u : ℝ) ≤ -1 := by exact_mod_cast (show q.u ≤ -1 by omega)
    have b : (q.v : ℝ) ≤ 0 := by exact_mod_cast n
    nlinarith [q.orth]

theorem v_ne_zero : q.v ≠ 0 := by have := q.signs; omega

theorem moving_ne : q.otherW ≠ o.w := by
  intro eq
  have e := q.other_orth
  rw [eq] at e
  have v : (q.v : ℝ) ≠ 0 := by exact_mod_cast q.v_ne_zero
  have h : q.otherZ = o.z := mul_left_cancel₀ v (by linarith [q.orth])
  apply q.otherD_ne
  rw [otherD,h,eq,o.total]
  unfold w z
  ring

include q in
/-- Integral coordinates in `1,w` are unique. -/
theorem unique_linear {a b : ℤ} (h : (a : ℝ) + b * o.w = 0) : a = 0 ∧ b = 0 := by
  have c : (a : ℂ) + b * (o.w : ℂ) = 0 := by exact_mod_cast h
  have d := congrArg q.σ c
  simp only [map_add,map_intCast,map_mul,map_zero,← q.cast_otherW] at d
  have e : (a : ℝ) + b * q.otherW = 0 := by exact_mod_cast d
  have z : (b : ℝ) * (q.otherW - o.w) = 0 := by linarith
  have v := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr q.moving_ne)
  rw [v,zero_mul,add_zero] at h
  exact ⟨by exact_mod_cast h,by exact_mod_cast v⟩

/-- Divisibility holds for each coordinate separately. -/
theorem divides_coordinates (pu : IsPseudoUnitary C) {a b s t : ℤ}
    (fixed : o.z = (s : ℝ) + t * o.w) (mass : D = (a : ℝ) + b * o.w) :
    (q.f : ℤ) ∣ a ∧ (q.f : ℤ) ∣ b := by
  obtain ⟨x,y,z,h⟩ := q.integral_quotient pu
  rw [fixed] at h
  have rel : ((a - (q.f : ℤ)*(x + z*s) : ℤ) : ℝ) +
      ((b - (q.f : ℤ)*(y + z*t) : ℤ) : ℝ) * o.w = 0 := by
    push_cast
    linear_combination h - mass
  obtain ⟨u,v⟩ := q.unique_linear rel
  exact ⟨⟨_,sub_eq_zero.mp u⟩,⟨_,sub_eq_zero.mp v⟩⟩

/-- The orthogonality sign removes all other codegrees below thirteen. -/
theorem alternatives :
    q.u = 0 ∨ ((q.u = 1 ∨ q.u = -1) ∧ (q.v = -q.u ∨ q.v = -2*q.u)) ∨
      q.f = 11 ∨ 13 ≤ q.f := by
  by_cases hi : 13 ≤ q.f
  · exact .inr (.inr (.inr hi))
  have le : (q.f : ℤ) < 13 := by exact_mod_cast (not_le.mp hi)
  have e := q.f_cast (K := ℤ)
  simp only [Int.cast_id] at e
  have hu : -2 ≤ q.u ∧ q.u ≤ 2 := by
    constructor
    · by_contra! z
      nlinarith [show q.u ≤ -3 by omega,sq_nonneg q.v,sq_nonneg (q.u + 3)]
    · by_contra! z
      nlinarith [show 3 ≤ q.u by omega,sq_nonneg q.v,sq_nonneg (q.u - 3)]
  have hv : -3 ≤ q.v ∧ q.v ≤ 3 := by
    constructor
    · by_contra! z
      nlinarith [show q.v ≤ -4 by omega,sq_nonneg q.u,sq_nonneg (q.v + 4)]
    · by_contra! z
      nlinarith [show 4 ≤ q.v by omega,sq_nonneg q.u,sq_nonneg (q.v - 4)]
  have h := q.signs
  generalize q.u = x, q.v = y at hu hv h e ⊢
  obtain ⟨hx,hx'⟩ := hu
  obtain ⟨hy,hy'⟩ := hv
  interval_cases x <;> interval_cases y
  all_goals norm_num at h
  all_goals norm_num at e
  all_goals norm_num
  all_goals omega

end CatLib.RankFive.InvolutionOrbit.Orbit

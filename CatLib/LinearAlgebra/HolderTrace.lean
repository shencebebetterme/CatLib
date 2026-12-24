/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:03:55 +08:00
-/
module

public import CatLib.LinearAlgebra.Modulus

/-! # Reduction of Hölder equality to equality for a positive trace pairing

For positive `a,b` let `z` be the polar factor of `a*b`. Positivity
of the trace pairing of `(1-z)⁎ a (1-z)` and `b` bounds twice the
trace norm by the sum of the trace and the Hölder bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open WeightedLp
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
  {x y : A} {a : ℝ}

theorem pairing_polarization (ht : IsPositiveTrace t)
    (hx : IsStarSquare x) (hy : IsStarSquare y) (z : A) :
    2 * (t (star z * (x*y))).re ≤ (t (x*y)).re + (t (star z * x * (z*y))).re := by
  have p : IsStarSquare (star (1-z) * x * (1-z)) := by
    obtain ⟨u,rfl⟩ := hx
    exact ⟨u*(1-z),by rw [star_mul,mul_assoc _ (star u),mul_assoc,mul_assoc]⟩
  have h := (Complex.nonneg_iff.mp (ht.positive_pair p hy)).1
  have e : (t (x * (z*y))).re = (t (star z * (x*y))).re := by
    rw [← Complex.conj_re (t (star z * (x*y))),← Complex.star_def,← ht.2.1,
      star_mul,star_star,star_mul,hx.star_eq,hy.star_eq,mul_assoc y,ht.1 y,mul_assoc]
  simp only [star_sub,star_one,sub_mul,mul_sub,mul_one,one_mul,map_sub,Complex.sub_re,
    mul_assoc,e] at h
  rw [mul_assoc (star z) x]
  linarith

variable [FiniteDimensional ℂ A]
local notation "s" => ht.schatten
attribute [local irreducible] schatten

theorem positive_holder_refinement (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hx : IsStarSquare x) (hy : IsStarSquare y) :
    2 * s 1 (x*y) ≤ (t (x*y)).re + s a x * s (1-a) y := by
  let z := ht.polar (x*y)
  have h := ht.pairing_polarization hx hy z
  have m : (t (star z * (x*y))).re = s 1 (x*y) := by
    rw [show z = ht.polar (x*y) from rfl,ht.polar_adjoint,ht.modulus_trace]
  rw [m] at h
  have n : s 0 z ≤ 1 := ht.polar_bound _
  have l : s 0 (star z) ≤ 1 := by rw [ht.schatten_star (by simp)]; exact n
  exact h.trans (add_le_add_right ((Complex.re_le_norm _).trans
    ((ht.holder_mul ha _ _).trans (mul_le_mul (ht.left_contraction ha l x)
      (ht.left_contraction (compl_mem ha) n y)
      (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _)))) _)

theorem modulus_product (x y : A) : s 1 (ht.modulus x * ht.modulus (star y)) = s 1 (x*y) := by
  have n (w : A) : s 0 (star (ht.polar w)) ≤ 1 := by
    rw [ht.schatten_star (by simp)]; exact ht.polar_bound _
  have h : s 0 (ht.polar (star y)) ≤ 1 := ht.polar_bound _
  have k : ht.modulus (star y) = y * ht.polar (star y) := by
    conv_lhs => rw [← (ht.modulus_positive _).star_eq,← ht.polar_adjoint,star_mul,star_star,star_star]
  have r : ht.modulus (star y) * star (ht.polar (star y)) = y := by
    rw [← (ht.modulus_positive _).star_eq,← star_mul,ht.polar_mul,star_star]
  refine le_antisymm ?_ ?_
  · rw [k,← ht.polar_adjoint x,mul_assoc (star (ht.polar x)),← mul_assoc x]
    exact (ht.left_contraction (by simp) (n x) _).trans (ht.right_contraction (by simp) h _)
  conv_lhs => rw [← r,← ht.polar_mul x,← mul_assoc,mul_assoc (ht.polar x)]
  exact (ht.right_contraction (by simp) (n (star y)) _).trans
    (ht.left_contraction (by simp) (ht.polar_bound _) _)

theorem holder_trace_iff (ha : a ∈ Set.Icc (0 : ℝ) 1) (x y : A) :
    s 1 (x*y) = s a x * s (1-a) y ↔
      (t (ht.modulus x * ht.modulus (star y))).re = s a x * s (1-a) y := by
  have h := ht.positive_holder_refinement ha (ht.modulus_positive x) (ht.modulus_positive (star y))
  rw [ht.modulus_product,ht.schatten_modulus ha,ht.schatten_modulus (compl_mem ha),
    ht.schatten_star (compl_mem ha)] at h
  have l := (ht.re_le_schatten _).trans_eq (ht.modulus_product x y)
  have u := ht.holder_one ha x y
  exact ⟨fun e => by linarith,fun e => by linarith⟩

end CatLib.IsPositiveTrace

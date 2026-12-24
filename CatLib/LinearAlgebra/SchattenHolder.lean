/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:58:35 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenInterpolation
public import CatLib.LinearAlgebra.SchattenOperator

/-! # Interpolation triangles and Hölder's product inequality

The vertices for multiplication are related to those for convolution
by replacing each reciprocal exponent by its complement. This gives
a common proof of the two interpolation steps. See Liu–Palcoux–Wu,
Propositions 4.1 and 5.14.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option maxHeartbeats 650000

namespace WeightedLp

def ConvexExponents (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ ⦃θ a b c d r s : ℝ⦄, θ ∈ Set.Icc (0 : ℝ) 1 →
    a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
    c ∈ Set.Icc (0 : ℝ) 1 → d ∈ Set.Icc (0 : ℝ) 1 →
    r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
    P a c r → P b d s → P (interp θ a b) (interp θ c d) (interp θ r s)

namespace ConvexExponents
variable {P : ℝ → ℝ → ℝ → Prop} {a b r : ℝ} (h : ConvexExponents P)
include h

theorem compl : ConvexExponents (fun a b r => P (1-a) (1-b) (1-r)) := by
  intro θ a b c d r s hθ ha hb hc hd hr hs h₀ h₁
  rw [← interp_compl,← interp_compl,← interp_compl]
  exact h hθ (compl_mem ha) (compl_mem hb) (compl_mem hc) (compl_mem hd)
    (compl_mem hr) (compl_mem hs) h₀ h₁

theorem triangle (x : P 0 0 0) (y : P 1 0 1) (z : P 0 1 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 1) (e : a+b = r) : P a b r := by
  have t : r ∈ Set.Icc (0 : ℝ) 1 := ⟨e ▸ add_nonneg ha hb,hr⟩
  rcases t.1.eq_or_lt with l|p
  · rwa [show a = 0 by linarith,show b = 0 by linarith,← l]
  have u : b/r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb p.le,(div_le_one p).mpr (by linarith)⟩
  have k := h u (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) y z
  have v : interp (b/r) 1 0 = a/r := by
    simp only [interp,mul_one,mul_zero,add_zero]
    field_simp
    linarith
  have m := h t (by simp) (interp_mem u (by simp) (by simp)) (by simp)
    (interp_mem u (by simp) (by simp)) (by simp) (interp_mem u (by simp) (by simp)) x k
  rw [v,show interp (b/r) 1 1 = 1 by simp [interp]] at m
  simpa [interp,mul_div_cancel₀ _ p.ne'] using m

theorem young (x : P 1 1 1) (y : P 0 1 0) (z : P 1 0 0)
    (ha : a ≤ 1) (hb : b ≤ 1) (hr : 0 ≤ r) (e : a+b = 1+r) : P a b r := by
  simpa using h.compl.triangle (by simpa using x) (by simpa using y) (by simpa using z)
    (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (sub_le_self 1 hr) (by linarith)

end ConvexExponents
end WeightedLp

namespace IsPositiveTrace
open WeightedLp
attribute [local irreducible] schatten
variable {A B C : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [FiniteDimensional ℂ A]
    [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] [FiniteDimensional ℂ B]
    [Ring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C] [FiniteDimensional ℂ C]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} {v : C →ₗ[ℂ] ℂ}
    (ht : IsPositiveTrace t) (hu : IsPositiveTrace u) (hv : IsPositiveTrace v)

theorem bilinear_convex (T : A →ₗ[ℂ] B →ₗ[ℂ] C) {K : ℝ} (hK : 0 ≤ K) :
    ConvexExponents (fun a b r => ht.BilinearBound hu hv T a b r K) := by
  intro θ a b c d r s hθ ha hb hc hd hr hs l m
  have w := ht.interpolate_bilinear hu hv T hθ ha hb hc hd hr hs hK hK l m
  rwa [← Real.rpow_add_of_nonneg hK (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,Real.rpow_one] at w

theorem one_mul_op (x y : A) :
    ht.schatten 1 (x*y) ≤ ht.schatten 1 x * ht.schatten 0 y := by
  apply ht.schatten_le_mul (by simp)
    (mul_nonneg (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _))
  intro z hz
  rw [sub_self] at hz
  rw [mul_assoc]
  have k := ht.holder_mul (a := 1) (by simp) x (y*z)
  rw [sub_self] at k
  exact k.trans (mul_le_mul_of_nonneg_left ((ht.op_mul _ _).trans
    (mul_le_of_le_one_right (ht.schatten_nonneg _ _) hz)) (ht.schatten_nonneg _ _))

theorem op_mul_one (x y : A) :
    ht.schatten 1 (x*y) ≤ ht.schatten 0 x * ht.schatten 1 y := by
  have h := ht.one_mul_op (star y) (star x)
  rwa [← star_mul,ht.schatten_star (by simp),ht.schatten_star (by simp),
    ht.schatten_star (by simp),mul_comm] at h

theorem product_holder {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 1) (e : a+b = r)
    (x y : A) : ht.schatten r (x*y) ≤ ht.schatten a x * ht.schatten b y := by
  have k := ht.bilinear_convex ht ht (LinearMap.mul ℂ A) zero_le_one
  have m : ht.BilinearBound ht ht (LinearMap.mul ℂ A) a b r 1 :=
    k.triangle (fun u v => by rw [one_mul]; exact ht.op_mul u v)
      (fun u v => by rw [one_mul]; exact ht.one_mul_op u v)
      (fun u v => by rw [one_mul]; exact ht.op_mul_one u v) ha hb hr e
  exact (m x y).trans_eq (one_mul _)

theorem holder_one {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (x y : A) : ht.schatten 1 (x*y) ≤ ht.schatten a x * ht.schatten (1-a) y :=
  ht.product_holder ha.1 (compl_mem ha).1 le_rfl (add_sub_cancel _ _) x y

end IsPositiveTrace
end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:28:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeTop
import Mathlib.Tactic.Module

/-! # Positive root commutation laws on a triple bond

Applying the skew adjoint four times (short reflection) or twice
(long reflection) to the opposite Serre relation gives the commutation
law needed for the final step in each transformed Serre relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.TripleEdge
set_option backward.isDefEq.respectTransparency false

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
variable (q p : kˣ) (x y : R)
local notation "W" => weight q

private def delta (a : ℤ) : R →ₗ[k] R where
  toFun := bracket (W a) x
  map_add' u v := by simp only [bracket, mul_add, add_mul, smul_add]; abel
  map_smul' r u := by
    simp only [bracket, mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_sub]
    rw [smul_comm]

private theorem prod (a b c : ℤ) (u v : R) (e : c = a+b := by decide) :
    delta q x c (u*v) = delta q x a u * v + W a • (u * delta q x b v) := by
  change bracket (W c) x (u*v) = bracket (W a) x u * v + W a • (u * bracket (W b) x v)
  simp only [bracket, e, weight_add, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, mul_assoc, smul_sub, smul_smul]
  abel

private theorem first_two (a b c : R) (ha : delta q x 3 y = a)
    (hb : delta q x 1 a = b) (hc : delta q x (-1) b = c)
    (hs : a*y - W (-3) • (y*a) = 0) :
    c*y - W 3 • (y*c) + (W 1 + W (-1) - W (-3)) • (b*a) +
      (W 2 - 1 - W (-2)) • (a*b) = 0 := by
  have h₁ : b*y - y*b + (W 1 - W (-3)) • (a*a) = 0 := by
    rw [← map_zero (delta q x 4), ← hs, map_sub, map_smul, prod q x 1 3 4,
      prod q x 3 1 4, ha, hb, smul_add, smul_smul, ← weight_add, neg_add_cancel,
      weight_zero, one_smul, sub_smul]
    abel
  rw [← map_zero (delta q x 2), ← h₁, map_add, map_sub, map_smul,
    prod q x (-1) 3 2, prod q x 3 (-1) 2, prod q x 1 1 2, ha, hb, hc]
  simp only [sub_smul, add_smul, one_smul, smul_add, smul_smul, sub_mul, ← weight_add]
  norm_num
  abel

private theorem short_aux (a b c : R) (ha : delta q x 3 y = a)
    (hb : delta q x 1 a = b) (hc : delta q x (-1) b = c)
    (hd : delta q x (-3) c = 0) (hs : a*y - W (-3) • (y*a) = 0)
    (hn : W 2 + W (-2) ≠ 0) : c*b = W (-3) • (b*c) := by
  have h₂ := first_two q x y a b c ha hb hc hs
  have h₃ : (W 1 + W (-1)) • (c*a - a*c) + (W 2 - W (-4)) • (b*b) = 0 := by
    rw [← map_zero (delta q x 0), ← h₂, map_add, map_add, map_sub, map_smul,
      map_smul, map_smul, prod q x (-3) 3 0, prod q x 3 (-3) 0, prod q x (-1) 1 0,
      prod q x 1 (-1) 0, ha, hb, hc, hd]
    simp only [mul_zero, zero_mul, smul_zero, zero_add, add_zero, sub_smul,
      add_smul, one_smul, smul_add, smul_sub, smul_smul, sub_mul, add_mul, one_mul, ← weight_add]
    norm_num
    abel
  apply sub_eq_zero.mp
  apply smul_right_injective _ hn
  dsimp only
  rw [smul_zero, ← map_zero (delta q x (-2)), ← h₃, map_add, map_smul, map_smul, map_sub,
    prod q x (-3) 1 (-2), prod q x 1 (-3) (-2), prod q x (-1) (-1) (-2), hb, hc, hd]
  simp only [mul_zero, zero_mul, smul_zero, zero_add, add_zero, sub_smul,
    add_smul, smul_add, smul_sub, smul_smul, sub_mul, add_mul, ← weight_add]
  norm_num
  abel

private theorem long_aux (a c d : R) (ha : delta q x 3 y = a)
    (hb : delta q x (-3) a = 0) (hc : y*a - W (-1) • (a*y) = c)
    (hd : y*c - W 1 • (c*y) = d) (hs : y*d - W 3 • (d*y) = 0)
    (hn : W 7 + W 1 ≠ 0) : bracket (W (-3)) a (bracket (W (-1)) a c) = 0 := by
  have h₁ : delta q x 0 c = (1 - W (-4)) • (a*a) := by
    rw [← hc, map_sub, map_smul, prod q x 3 (-3) 0, prod q x (-3) 3 0,
      ha, hb, zero_mul, mul_zero, zero_add, smul_zero, add_zero, smul_smul, ← weight_add,
      sub_smul, one_smul]
    rfl
  have he : y*(a*a) = c*a + W (-1) • (a*c) + W (-2) • (a*(a*y)) := by
    rw [← hc, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc,
      smul_sub, smul_smul, ← weight_add, show -1 + -1 = (-2 : ℤ) by decide]
    abel
  let u := (W 2 + 1 - W (-2)) • (a*c) + (W 3 - W 1 - W (-1)) • (c*a)
  have hu : delta q x 3 d = u := by
    unfold u
    rw [← hd, map_sub, map_smul, prod q x 3 0 3, prod q x 0 3 3, ha, h₁,
      mul_smul_comm, he, smul_mul_assoc, mul_assoc]
    simp only [weight_zero, one_smul, sub_smul, add_smul, smul_add, smul_sub]
    simp only [smul_smul, ← weight_add]
    norm_num
    abel
  have hv : delta q x (-3) u = (((W 3 - W 1 + W (-3) - W (-5)) * (1 - W (-4))) • (a*(a*a))) := by
    unfold u
    rw [map_add, map_smul, map_smul, prod q x (-3) 0 (-3), prod q x 0 (-3) (-3), hb, h₁]
    simp only [mul_zero, zero_mul, smul_zero, zero_add, add_zero, sub_mul,
      mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_smul, sub_smul, add_smul, one_smul, smul_sub]
    simp only [smul_smul, ← weight_add]
    norm_num
    abel
  have h₂ : a*d + W 3 • (y*u) - W 3 • (u*y + W 3 • (d*a)) = 0 := by
    rw [← map_zero (delta q x 6), ← hs, map_sub, map_smul, prod q x 3 3 6 y, prod q x 3 3 6 d,
      ha, hu]
  have he' : y*(a*(a*a)) = c*(a*a) + W (-1) • (a*(c*a)) +
      W (-2) • (a*(a*c)) + W (-3) • (a*(a*(a*y))) := by
    rw [← mul_assoc y, sub_eq_iff_eq_add.mp hc, add_mul, smul_mul_assoc, mul_assoc a, he]
    simp only [mul_add, mul_smul_comm, smul_add, smul_smul, ← weight_add]
    norm_num
    abel
  apply smul_right_injective _ hn
  dsimp only
  rw [smul_zero, ← map_zero (delta q x 0), ← h₂, map_sub, map_add, map_smul, map_smul,
    map_add, map_smul, prod q x (-3) 3 0 a, prod q x 3 (-3) 0 y, prod q x (-3) 3 0 u,
    prod q x 3 (-3) 0 d, ha, hb, hu, hv]
  unfold u
  simp only [bracket, mul_zero, zero_mul, smul_zero, zero_add, add_zero, mul_add, mul_sub,
    add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, he', mul_smul, sub_smul,
    add_smul, one_smul, smul_add, smul_sub]
  simp only [smul_smul, ← weight_add]
  norm_num
  abel

theorem neg_param (hp : weight p 1 = W 3) : weight p (-1) = W (-3) := by
  apply mul_left_cancel₀ (show weight p 1 ≠ 0 from Units.ne_zero _)
  rw [← weight_add, hp, ← weight_add, add_neg_cancel, add_neg_cancel, weight_zero, weight_zero]

private theorem nonzero_sum (hn : ∀ n, quantumFactorial q n ≠ 0) (a : ℕ) (ha : 0 < a) :
    W a + W (-a) ≠ 0 := by
  have h := hn (a + (a-1) + 1)
  rw [quantumFactorial_succ, quantumInteger, ← weight_eq, ← weight_eq] at h
  intro e
  apply h
  have : ((↑(a + (a-1) + 1 : ℕ)) : ℤ) = a+a := by omega
  rw [this, neg_add, weight_add, weight_add, eq_neg_of_add_eq_zero_left e, neg_mul_neg,
    sub_self, zero_div, mul_zero]

theorem short_commute (hp : weight p 1 = W 3) (hs : serre q 3 x y = 0)
    (hs' : serre p 1 y x = 0) (hn : ∀ n, quantumFactorial q n ≠ 0) :
    bracket (weight p (-1)) (adString q⁻¹ (-3) x y 3) (adString q⁻¹ (-3) x y 2) = 0 := by
  have hd := (serre_inv q x y 3).trans hs
  have he := SingleEdge.right p x y hs'
  rw [hp, neg_param q p hp] at he
  rw [neg_param q p hp]
  apply sub_eq_zero.mpr
  apply short_aux q x y (bracket (W 3) x y) _ _ rfl
  · norm_num [adString_succ, weight_inv]; rfl
  · norm_num [adString_succ, weight_inv]; rfl
  · norm_num [serre, adString_succ, weight_inv] at hd
    exact hd
  · exact sub_eq_zero.mpr he
  · exact nonzero_sum q hn 2 (by decide)

theorem long_commute (hp : weight p 1 = W 3) (hs : serre p 1 x y = 0)
    (hs' : serre q 3 y x = 0) (hn : ∀ n, quantumFactorial p n ≠ 0) :
    adString q⁻¹ (-1) (bracket (W 3) x y) y 3 = 0 := by
  let a := bracket (W 3) x y
  let c := bracket (W (-1)) y a
  let d := bracket (W 1) y c
  have hb := SingleEdge.left p x y hs
  rw [hp, neg_param q p hp] at hb
  have hc : bracket (W (-3)) y x = - W (-3) • a := by
    simp only [a, bracket, smul_sub, smul_smul, neg_mul, ← weight_add, neg_add_cancel,
      weight_zero, neg_smul, one_smul]
    abel
  have he : y*d - W 3 • (d*y) = 0 := by
    norm_num [serre, adString_succ] at hs'
    have es (u : k) (v : R) : bracket u y (- W (-3) • v) = - W (-3) • bracket u y v := by
      rw [bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm u]
    rw [hc,es,es,es] at hs'
    exact (smul_eq_zero.mp hs').resolve_left (neg_ne_zero.mpr (Units.ne_zero _))
  have hv : W 7 + W 1 ≠ 0 := by
    have e : W 7 + W 1 = W 4 * (weight p 1 + weight p (-1)) := by
      rw [hp, neg_param q p hp, mul_add, ← weight_add, ← weight_add]; rfl
    rw [e]
    exact mul_ne_zero (Units.ne_zero _) (nonzero_sum p hn 1 (by decide))
  have hh := long_aux q x y a c d rfl (sub_eq_zero.mpr hb) rfl rfl he hv
  have hca : bracket (W 1) a y = - W 1 • c := by
    simp only [c, bracket, smul_sub, smul_smul, neg_mul, ← weight_add, add_neg_cancel,
      weight_zero, neg_smul, one_smul]
    abel
  have es (u : k) (v : R) : bracket u a (- W 1 • v) = - W 1 • bracket u a v := by
    rw [bracket, bracket, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm u]
  change adString q⁻¹ (-1) a y 3 = 0
  norm_num [adString_succ, weight_inv]
  rw [hca,es,es,hh,smul_zero]

end CatLib.QuantumGroup.TripleEdge

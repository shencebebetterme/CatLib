/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:31:43 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleSerre
import Mathlib.Tactic.Module

/-! # First-order transformed Serre relations on a triple bond

The rank-one lowering recurrence computes the top brackets with the
opposite generator. The positive commutation laws imply the transformed
Serre bounds in the two orientations.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.TripleEdge
open DoubleEdge
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [Ring R] [Algebra k R] (q p : kˣ) (x y B H : R)
local notation "W" => weight q
local notation "A" => bracket (W 3) x y
local notation "C" => bracket (W 1) x A

private theorem lower_step (h : Action q x y B H 3) (u v : R) (c : k) (a : ℤ)
    (hu : bracket (W (a+2)) x v = u) (ht : H*u = W (2*a) • (u*H))
    (hl : bracket (W (-a)) u B = c • v) :
    bracket (W (2-a)) (bracket (W a) x u) B =
      (c + W 2 * quantumInteger k q a) • u := by
  have he : quantumInteger k q a = (W a - W (-a))*((q : k) - (q : k)⁻¹)⁻¹ := by
    rw [quantumInteger, ← weight_eq, ← weight_eq, div_eq_mul_inv]
  have hh : c • u = c • (x*v) - c • W (a+2) • (v*x) := by
    rw [← hu, bracket, smul_sub]
  rw [bracket, bracket, sub_mul, mul_assoc x u, sub_eq_iff_eq_add'.mp hl, mul_add, mul_smul_comm (W (-a)),
    ← mul_assoc x B, h.self, smul_mul_assoc (W a), mul_assoc u x, h.self, mul_sub u,
    mul_smul_comm (W 2), ← mul_assoc u B, sub_eq_iff_eq_add'.mp hl,
    add_smul, hh, he]
  simp only [add_mul, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add,
    mul_assoc, one_mul, mul_one, ht, smul_smul]
  rw [show (2 : ℤ)-a = -a+2 by omega, show (2 : ℤ)*a = a+a by omega, weight_add, weight_add,
    weight_add]
  have hw : W (-a) * W a = 1 := by rw [← weight_add, neg_add_cancel, weight_zero]
  rw [mul_left_comm (W (-a)) (W 2) (_ * (W a * W a)), mul_left_comm (W (-a)) _ (W a * W a),
    ← mul_assoc (W (-a)) (W a), hw, one_mul]
  module

private theorem torus_first (h : Action q x y B H 3) :
    H*A = W 2 • (A*H) := by
  rw [bracket, mul_sub, ← mul_assoc H x, h.self_torus, smul_mul_assoc,
    mul_assoc x H, h.other_torus, mul_smul_comm, smul_smul,
    mul_smul_comm, ← mul_assoc H y, h.other_torus, smul_mul_assoc, mul_assoc y H,
    h.self_torus, mul_smul_comm (W (-4)), smul_smul (W (2*((3 : ℕ) : ℤ)))]
  simp only [sub_mul, smul_mul_assoc, smul_sub, mul_assoc, smul_smul, ← weight_add]
  norm_num

private theorem torus_second (h : Action q x y B H 3) :
    H*C = W (-2) • (C*H) := by
  rw [bracket, mul_sub, ← mul_assoc H x, h.self_torus, smul_mul_assoc,
    mul_assoc x H, torus_first q x y B H h, mul_smul_comm, smul_smul,
    mul_smul_comm, ← mul_assoc H A, torus_first q x y B H h, smul_mul_assoc, mul_assoc A H,
    h.self_torus, mul_smul_comm (W (-4)), smul_smul (W 2)]
  simp only [sub_mul, smul_mul_assoc, smul_sub, mul_assoc, smul_smul, ← weight_add]
  norm_num

private theorem lower_two (h : Action q x y B H 3) :
    bracket (W 1) C B = (W 2 * (quantumInteger k q 3 + quantumInteger k q 1)) • A := by
  have e := first q x y B H h
  norm_num at e
  rw [mul_add]
  exact lower_step q x y B H h A y _ 1 rfl (torus_first q x y B H h) e

private theorem square (h₁ : quantumInteger k q 1 = 1) :
    quantumInteger k q 3 + quantumInteger k q 1 =
      quantumInteger k q 2 * quantumInteger k q 2 := by
  have h₂ : quantumInteger k q 2 = W (-1) + W 1 := by
    rw [show (2 : ℤ) = 1+1 by decide, quantumInteger_add, h₁, mul_one, mul_one]
  rw [show (3 : ℤ) = 2+1 by decide, quantumInteger_add, h₁, h₂, mul_one,
    add_mul, mul_add (W 1), ← weight_add, ← weight_add, add_neg_cancel, weight_zero,
    show (1 : ℤ)+1 = 2 by decide]
  ring

theorem second (h : Action q x y B H 3) (h₁ : quantumInteger k q 1 = 1)
    (hn : ∀ n, quantumFactorial q n ≠ 0) :
    bracket (W 1) ((quantumFactorial q 2)⁻¹ • adString q⁻¹ (-3) x y 2) B =
      (W 2 * quantumInteger k q 2) • A := by
  have he : adString q⁻¹ (-3) x y 2 = C := by norm_num [adString_succ, weight_inv]
  have h₂ : quantumFactorial q 2 = quantumInteger k q 2 := by
    rw [quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_zero,
      show ((0+1 : ℕ) : ℤ) = 1 by rfl, h₁, one_mul, one_mul]
    rfl
  rw [he, bracket, smul_mul_assoc, mul_smul_comm, smul_comm (W 1), ← smul_sub, ← bracket,
    lower_two q x y B H h, square q h₁, ← mul_assoc, mul_smul, smul_comm (W 2 * _),
    ← h₂, inv_smul_smul₀ (hn 2)]

private theorem third (h : Action q x y B H 3) (hn : ∀ n, quantumFactorial q n ≠ 0) :
    bracket (W 3) (root q x y 3) B =
      W 2 • ((quantumFactorial q 2)⁻¹ • adString q⁻¹ (-3) x y 2) := by
  have he := lower_step q x y B H h C A (W 2 * (quantumInteger k q 3 + quantumInteger k q 1))
    (-1) (by norm_num) (by norm_num; exact torus_second q x y B H h)
    (by rw [neg_neg]; exact lower_two q x y B H h)
  rw [quantumInteger_neg, ← mul_add, add_neg_cancel_right] at he
  have h₂ : adString q⁻¹ (-3) x y 2 = C := by norm_num [adString_succ, weight_inv]
  have h₃ : adString q⁻¹ (-3) x y 3 = bracket (W (-1)) x C := by
    norm_num [adString_succ, weight_inv]
  have hq : quantumFactorial q 3 * (quantumFactorial q 2)⁻¹ = quantumInteger k q 3 := by
    rw [quantumFactorial_succ, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hn 2), one_mul]
    rfl
  rw [root, Nat.cast_ofNat, h₂, h₃, bracket, smul_mul_assoc, mul_smul_comm,
    smul_comm (W 3), ← smul_sub, ← bracket]
  rw [show 2 - (-1 : ℤ) = 3 by decide] at he
  rw [he, ← hq, mul_smul, mul_smul, smul_comm (W 2), inv_smul_smul₀ (hn 3)]

theorem short (h : Action q x y B H 3) (hp : weight p 1 = W 3)
    (hs : serre q 3 x y = 0) (hs' : serre p 1 y x = 0)
    (_h₁ : quantumInteger k q 1 = 1) (hn : ∀ n, quantumFactorial q n ≠ 0) :
    serre p 1 (root q x y 3) B = 0 ∧
    adString p⁻¹ (-1) (root q x y 3) B 1 =
      W 2 • ((quantumFactorial q 2)⁻¹ • adString q⁻¹ (-3) x y 2) := by
  have he := third q x y B H h hn
  constructor
  · rw [← serre_inv, serre, adString_succ, adString_succ, adString_zero, Nat.cast_one,
      Nat.cast_zero, mul_zero, add_zero, weight_inv, weight_inv, neg_neg,
      show -(-1+2*1 : ℤ) = -1 by decide, hp, he, root, Nat.cast_ofNat]
    have hc := sub_eq_zero.mp (short_commute q p x y hp hs hs' hn)
    rw [bracket, sub_eq_zero]
    simp only [mul_smul_comm, smul_mul_assoc, hc, smul_smul]
    congr 1
    ring
  · rw [adString_succ, adString_zero, Nat.cast_zero, mul_zero, add_zero, weight_inv,
      neg_neg, hp, he]

theorem long (h : Action q x y B H 1) (hp : W 1 = weight p 3)
    (hs : serre q 1 x y = 0) (hs' : serre p 3 y x = 0)
    (h₁ : quantumInteger k q 1 = 1) (hn : ∀ n, quantumFactorial q n ≠ 0) :
    serre p 3 (root q x y 1) B = 0 ∧
    adString p⁻¹ (-3) (root q x y 1) B 3 =
      W 2 • adString p⁻¹ (-1) (root q x y 1) y 2 := by
  have er : root q x y 1 = bracket (W 1) x y := by
    rw [root, quantumFactorial_succ, quantumFactorial_zero, one_mul, adString_succ,
      adString_zero, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, weight_inv, neg_neg,
      h₁, inv_one, one_smul]
  have he := first q x y B H h
  rw [Nat.cast_one, show (2 : ℤ)-1 = 1 by decide, h₁, mul_one, hp] at he
  have es (u : k) (v : R) :
      bracket u (bracket (weight p 3) x y) (W 2 • v) =
        W 2 • bracket u (bracket (weight p 3) x y) v := by
    simp only [bracket, mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [smul_comm u]
  have hh := long_commute p q x y hp hs hs' hn
  rw [← serre_inv, er, hp]
  norm_num [serre, adString_succ, weight_inv] at hh ⊢
  rw [he, es, es, es, hh, smul_zero]
  exact ⟨rfl,rfl⟩

end CatLib.QuantumGroup.TripleEdge

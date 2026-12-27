/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:44:30 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! # Quantum Serre polynomials as iterated brackets

For EGNO (5.14)–(5.15), put m = −aᵢⱼ. The integral Serre polynomial is
the iterated braided adjoint with parameters q⁻ᵐ, q²⁻ᵐ, …, qᵐ.
This formulation also works at roots of unity. For the braided adjoint
convention see Andruskiewitsch–Schneider, "Isomorphism classes and
automorphisms of finite Hopf algebras of type Aₙ", p. 2.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

section Weight
variable {k : Type*} [CommRing k]

/-- The eigenvalue qᵃ of toral conjugation. -/
def weight (q : kˣ) (a : ℤ) : k := ((q ^ a : kˣ) : k)

theorem weight_add (q : kˣ) (a b : ℤ) : weight q (a + b) = weight q a * weight q b := by
  simp [weight, zpow_add]

theorem weight_inv (q : kˣ) (a : ℤ) : weight q⁻¹ a = weight q (-a) := by
  simp [weight, zpow_neg]

@[simp] theorem weight_zero (q : kˣ) : weight q 0 = 1 := by simp [weight]

end Weight

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- The braided commutator in an associative algebra. -/
def bracket (t : k) (x y : R) : R := x * y - t • (y * x)

theorem bracket_comm (a b : k) (x y : R) :
    bracket a x (bracket b x y) = bracket b x (bracket a x y) := by
  simp only [bracket, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    mul_assoc, smul_smul]
  rw [mul_comm b a]
  abel

/-- Iterated adjoint with weight string a, a+2, …, a+2(n−1). -/
def adString (q : kˣ) (a : ℤ) (x y : R) : ℕ → R
  | 0 => y
  | n + 1 => bracket (weight q (a + 2 * n)) x (adString q a x y n)

variable (q : kˣ) (a : ℤ) (x y : R)

@[simp] theorem adString_zero : adString q a x y 0 = y := rfl

theorem adString_succ (n : ℕ) : adString q a x y (n + 1) =
    bracket (weight q (a + 2 * n)) x (adString q a x y n) := rfl

/-- Commuting the first operator to the outside reverses the direction of induction. -/
theorem adString_front (n : ℕ) : adString q a x y (n + 1) =
    bracket (weight q a) x (adString q (a + 2) x y n) := by
  induction n with
  | zero => simp [adString_succ]
  | succ n ih =>
    rw [adString_succ, ih, bracket_comm, adString_succ q (a + 2)]
    rw [show a + 2 * ((n + 1 : ℕ) : ℤ) = a + 2 + 2 * (n : ℤ) by push_cast; ring]

theorem adString_inv (n : ℕ) : adString q⁻¹ a x y n =
    adString q (-a - 2 * ((n : ℤ) - 1)) x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adString_succ, ih, weight_inv, adString_front q]
    push_cast
    congr 2 <;> ring

theorem adString_add (z : R) (n : ℕ) : adString q a x (y + z) n =
    adString q a x y n + adString q a x z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [adString_succ, ih, bracket, mul_add, add_mul, smul_add]
    abel

theorem map_adString {S : Type*} [Ring S] [Algebra k S] (f : R →ₐ[k] S) (n : ℕ) :
    f (adString q a x y n) = adString q a (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [adString_succ, bracket, map_sub, map_smul, map_mul, ih]

/-- The denominator-free quantum Serre polynomial with m = −aᵢⱼ. -/
def serre (q : kˣ) (m : ℕ) (x y : R) : R := adString q (-(m : ℤ)) x y (m + 1)

/-- Inversion of q reverses the symmetric string of commuting operators. -/
theorem serre_inv (m : ℕ) : serre q⁻¹ m x y = serre q m x y := by
  unfold serre
  rw [adString_inv]
  push_cast
  congr 1
  ring

theorem map_serre {S : Type*} [Ring S] [Algebra k S] (f : R →ₐ[k] S) (m : ℕ) :
    f (serre q m x y) = serre q m (f x) (f y) := map_adString _ _ _ _ f _

end CatLib.QuantumGroup

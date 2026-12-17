/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:49:25 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceCyclic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The negative cyclic metric form of order `4N²`

An explicit lift of the cyclic degrees gives the associator and braiding.
Their diagonal is `exp(-πi a²/(4N²))` and the monodromy pairing has
trivial radical. -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open AbelianThreeCocycle

variable (N : ℕ) [NeZero N]

abbrev modulus (N : ℕ) := 4 * N ^ 2
abbrev G (N : ℕ) := Multiplicative (ZMod (modulus N))
def degree (a : ℕ) : G N := Multiplicative.ofAdd (a : ZMod (modulus N))
def rep (a : G N) := a.toAdd.val

@[simp] theorem degree_rep (g : G N) : degree N (rep N g) = g := by
  simp [degree, rep]

omit [NeZero N] in
theorem degree_add (a b : ℕ) : degree N (a + b) = degree N a * degree N b := by
  simp [degree]

omit [NeZero N] in
theorem degree_mul (a b : ℕ) : degree N (a * b) = degree N a ^ b := by
  apply Multiplicative.toAdd.injective
  simp [degree, mul_comm]

omit [NeZero N] in
theorem degree_eq_one (a : ℕ) : degree N a = 1 ↔ modulus N ∣ a := by
  rw [← ZMod.natCast_eq_zero_iff]
  exact Multiplicative.ofAdd.injective.eq_iff

omit [NeZero N] in
theorem rep_degree (a : ℕ) : rep N (degree N a) = a % modulus N :=
  ZMod.val_natCast _ _

theorem rep_degree_one : rep N (degree N 1) = 1 := by
  have h := NeZero.pos N
  rw [rep_degree, Nat.mod_eq_of_lt (by unfold modulus; nlinarith)]

theorem carry (a b : G N) :
    (modulus N : ℤ) ∣ (rep N a : ℤ) + rep N b - rep N (a*b) := by
  let n := rep N a + rep N b
  have eq : rep N (a*b) = n % modulus N := ZMod.val_add _ _
  refine ⟨↑(n / modulus N), ?_⟩
  rw [eq, ← Nat.cast_add, sub_eq_iff_eq_add, ← Nat.cast_mul, ← Nat.cast_add, add_comm (modulus N * _)]
  exact_mod_cast (Nat.mod_add_div n (modulus N)).symm

/-- The negative primitive `8N²`-th root. -/
def root : ℂˣ := (Units.mk0
  (Complex.exp (2 * Real.pi * Complex.I / (2 * modulus N : ℕ))) (Complex.exp_ne_zero _))⁻¹

theorem primitive : IsPrimitiveRoot (root N) (2 * modulus N) :=
  (IsPrimitiveRoot.coe_units_iff.mp
    (show IsPrimitiveRoot ((Units.mk0 _ (Complex.exp_ne_zero _)) : ℂˣ).val (2 * modulus N)
      from Complex.isPrimitiveRoot_exp (2 * modulus N) (NeZero.ne _))).inv

theorem square_period : root N ^ ((modulus N : ℤ) * modulus N) = 1 := by
  rw [← Nat.cast_mul, zpow_natCast,
    show modulus N * modulus N = 2 * modulus N * (2 * N ^ 2) by unfold modulus; ring,
    pow_mul, (primitive N).pow_eq_one, one_pow]

theorem period : root N ^ ((2 : ℤ) * modulus N) = 1 := by
  exact_mod_cast (primitive N).pow_eq_one

/-- The explicit carry cocycle gives the required metric form, including
the nontrivial associator needed at even order. -/
def cocycle : cocycles (G N) ℂˣ :=
  ofCyclicLift (modulus N) (fun a => rep N a) (root N)
    (square_period N) (period N) (carry N)

def form : PreMetricForm ℂ (G N) := Laws.preMetricForm (cocycle N).property

theorem crossing (a b : G N) :
    (cocycle N).val.2 a b = root N ^ (rep N a * rep N b) := by
  change root N ^ ((rep N a : ℤ) * rep N b) = _
  rw [← Nat.cast_mul, zpow_natCast]

theorem quadratic (a : G N) : (form N).q a = root N ^ (rep N a ^ 2) := by
  rw [pow_two (rep N a)]
  exact crossing N a a

theorem polar (a b : G N) :
    polarization (form N).q a b = root N ^ (2 * (rep N a * rep N b)) := by
  change (cocycle N).val.2 (a*b) (a*b) / ((cocycle N).val.2 a a * (cocycle N).val.2 b b) = _
  rw [diagonal_mul (cocycle N).property, mul_div_cancel_left, crossing, crossing,
    mul_comm (rep N b), two_mul, pow_add]

theorem polar_one_iff (a b : G N) :
    polarization (form N).q a b = 1 ↔ modulus N ∣ rep N a * rep N b := by
  rw [polar, (primitive N).pow_eq_one_iff_dvd]
  exact Nat.mul_dvd_mul_iff_left (by decide)

theorem metric : (form N).IsMetric := by
  intro g h
  have e := (polar_one_iff N g (degree N 1)).mp (h _)
  rw [rep_degree_one, mul_one, ← degree_eq_one, degree_rep] at e
  exact e

end CatLib.CyclicMetric

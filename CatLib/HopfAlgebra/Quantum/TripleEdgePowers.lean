/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:32:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleEdgeAction

/-! # Powers after substituting a second pair of quantum generators -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
open MulOpposite Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι R : Type} [Field k] [Ring R] [Algebra Frac R]
  (D : Datum k ι) (s : Half) (i j : ι)
local notation "G" => generic D
local notation "q" => (Datum.param (generic D) i)
local notation "p" => (Datum.param (generic D) j)
local notation "a" => D.mult i j
local notation "b" => D.mult j i

theorem off_pow (x y : R) (u v : ℕ → R)
    (hu : ∀ n, x^n = quantumFactorial q n • u n)
    (hv : ∀ n, y^n = quantumFactorial p n • v n)
    (hs : serre q a x y = 0) (n : ℕ) :
    (offScale D s i ^ a • DoubleEdge.root q x y a)^n =
    quantumFactorial p n • (offScale D s i ^ (n*a) •
      ∑ t ∈ range (n*a+1), (-weight q 1)^t • (u (n*a-t) * v n * u t)) := by
  have hn (t : ℕ) : quantumFactorial q t ≠ 0 := factorial_ne_zero (D.pos i) t
  have he : adString q⁻¹ (-(a : ℤ)) x y a =
      quantumFactorial q a • DoubleEdge.root q x y a := by
    rw [DoubleEdge.root, smul_inv_smul₀ (hn a)]
  rw [smul_pow, ← pow_mul, Nat.mul_comm a n,
    ← Adjoint.divided_power q x p y _ _ _ hu hv _ hs he n (hn _), smul_comm]

theorem self_pow (z h : R) (u : ℕ → R) (he : h*z = weight q 2 • (z*h))
    (hu : ∀ n, z^n = quantumFactorial q n • u n) (n : ℕ) :
    (selfScale D s i • -(h*z))^n = quantumFactorial q n •
      ((-weight q ((match s with | .pos => 1 | .neg => -1) + n))^n • (u n * h^n)) := by
  rw [he, smul_neg, smul_smul, ← neg_smul, ← neg_mul, smul_pow,
    product_power q z h he, smul_smul, scalar, hu, smul_mul_assoc, smul_comm]
  cases s <;> rfl

theorem pair_pow (A B : R) (u v : ℕ → R)
    (hu : ∀ n, (offScale D s i ^ a • A)^n = quantumFactorial p n • u n)
    (hv : ∀ n, (selfScale D s i • B)^n = quantumFactorial q n • v n)
    (hs : serre p b A B = 0) (n : ℕ) :
    quantumFactorial q n •
      (∑ t ∈ range (n*b+1), (-weight p 1)^t • (u (n*b-t) * v n * u t)) =
    (((quantumFactorial p b)⁻¹ * ((offScale D s i ^ a)^b * selfScale D s i)) •
      adString p⁻¹ (-(b : ℤ)) A B b)^n := by
  have hn (t : ℕ) : quantumFactorial p t ≠ 0 := factorial_ne_zero (D.pos j) t
  apply Adjoint.divided_power p _ q _ _ u v hu hv b _ _ n (hn _)
  · rw [serre, adString_smul, ← serre, hs, smul_zero]
  · rw [adString_smul, mul_smul (quantumFactorial p b)⁻¹, smul_inv_smul₀ (hn b)]

local notation "x" => root D s i
local notation "y" => root D s j
local notation "h" => toral D (opposite s) i
local notation "z" => root D (opposite s) i
local notation "A" => DoubleEdge.root q (op x) (op y) a
local notation "B" => -(op h * op z)

theorem reverse_off_pow (hij : i ≠ j) (n : ℕ) :
    (offScale D s i ^ a • A)^n = quantumFactorial p n • op (reverseOff D i s j n) := by
  have he := off_pow D s i j (op x) (op y) (op ∘ divided D s i) (op ∘ divided D s j)
    (fun t => by simp [← op_pow, root_pow]) (fun t => by simp [← op_pow, root_pow])
    (op_serre q a x y (relation D s i j hij)) n
  apply unop_injective
  rw [he]
  simp only [unop_smul, Finset.unop_sum, unop_mul, Function.comp_apply, unop_op, ← mul_assoc]
  rfl

theorem reverse_self_pow (n : ℕ) :
    (selfScale D s i • B)^n = quantumFactorial q n • op (reverseSelf D i s n) := by
  have he := self_pow D s i (op z) (op h) (op ∘ divided D (opposite s) i)
    (op_toral_opposite D s) (fun t => by simp [← op_pow, root_pow]) n
  apply unop_injective
  rw [he, unop_smul, unop_smul, unop_mul, unop_pow, unop_op, Function.comp_apply,
    unop_op, unop_smul, unop_op]
  cases s <;> rfl

end CatLib.QuantumGroup.Lusztig.Edge

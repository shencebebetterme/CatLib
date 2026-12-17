/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

/-! # Primitive elements in finite dimension (§5.9.1) -/

@[expose] public section
noncomputable section

namespace CatLib

open Coalgebra TensorProduct Finset Module
open scoped TensorProduct Classical

variable {k H : Type*} [Field k] [Ring H] [Bialgebra k H]

/-- Slicing the coproduct against a functional vanishing at the unit lowers
the degree of a power of a primitive element. -/
private theorem slice_power {x : H} (hx : Bialgebra.IsPrimitiveElem k x)
    (f : Dual k H) (h₁ : f 1 = 0) (n : ℕ) :
    (TensorProduct.rid k H) (f.lTensor H (comul (x^n))) =
    ∑ i ∈ range n, ((n.choose i : k) * f (x^(n-i))) • x^i := by
  let a := x ⊗ₜ[k] (1 : H)
  let b := (1 : H) ⊗ₜ[k] x
  have hc : Commute a b := by
    change (x ⊗ₜ[k] 1) * (1 ⊗ₜ[k] x) = (1 ⊗ₜ[k] x) * (x ⊗ₜ[k] 1)
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h : comul x = a + b := hx.comul_eq_tmul_add_tmul.trans (add_comm _ _)
  rw [Bialgebra.comul_pow, h, hc.add_pow',
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i • (a^i * b^j))]
  simp only [map_sum, map_nsmul, a, b, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [sum_range_succ]
  simp only [Nat.sub_self, pow_zero, h₁, zero_smul, nsmul_zero, add_zero]
  apply sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul]

/-- EGNO 5.9.1. A finite-dimensional bialgebra in characteristic zero has
no nonzero primitives. Iterated slices take the nth power of a primitive to n!. -/
theorem finiteBialgebra_primitive_eq_zero [CharZero k] [FiniteDimensional k H]
    {x : H} (hx : Bialgebra.IsPrimitiveElem k x) : x = 0 := by
  by_contra hn
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one k hn
  let f := g - g 1 • (Coalgebra.counit (R := k) (A := H))
  have h₁ : f 1 = 0 := by simp [f]
  have hₓ : f x = 1 := by simp [f, hg, hx.counit_eq_zero]
  let D : End k H := (TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul
  have lowering (m : ℕ) : D (x^m) =
      ∑ i ∈ range m, ((m.choose i : k) * f (x^(m-i))) • x^i := slice_power hx f h₁ m
  have action (n : ℕ) : (∀ m < n, (D^n) (x^m) = 0) ∧
      (D^n) (x^n) = (n.factorial : k) • (1 : H) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have expansion (m : ℕ) : (D^(n+1)) (x^m) =
          ∑ i ∈ range m, ((m.choose i : k) * f (x^(m-i))) • (D^n) (x^i) := by
        rw [pow_succ, Module.End.mul_apply, lowering, map_sum]
        simp only [map_smul]
      constructor
      · intro m hm
        rw [expansion]
        exact sum_eq_zero fun i hi => by rw [ih.1 i (by have := mem_range.mp hi; omega), smul_zero]
      · rw [expansion, sum_range_succ, sum_eq_zero (fun i hi => by rw [ih.1 i (mem_range.mp hi), smul_zero]),
            zero_add, ih.2, Nat.choose_succ_self_right]
        simp [hₓ, Nat.factorial_succ, smul_smul]
  obtain ⟨n, _, eq⟩ := Module.End.exists_ker_pow_eq_ker_pow_succ D
  have z : x^n ∈ LinearMap.ker (D^n) := eq ▸ (action (n+1)).1 n n.lt_succ_self
  have v := (action n).2.symm.trans (LinearMap.mem_ker.mp z)
  have : (n.factorial : k) = 0 := by
    simpa using congrArg (Coalgebra.counit (R := k)) v
  exact (Nat.cast_ne_zero.mpr n.factorial_ne_zero) this

end CatLib

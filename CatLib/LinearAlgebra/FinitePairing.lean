/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:13:02 +08:00
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Module.BigOperators

/-!
# Finite rank from bounded dual families

A bilinear form may have infinite-dimensional source and target spaces.
If every family with `B(xᵢ,yⱼ) = δᵢⱼ` has at most `d` elements, a maximal
such family resolves the form as a sum of at most `d` rank-one pairings.
-/

@[expose] public section
namespace CatLib
open scoped BigOperators

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A bounded pairing has a finite biorthogonal expansion
`B(v,w) = ∑ i, B(v,yᵢ) * B(xᵢ,w)`, without a finiteness hypothesis on `V,W`. -/
theorem exists_finite_pairing (B : V →ₗ[k] W →ₗ[k] k) (d : ℕ)
    (bound : ∀ (n : ℕ) (x : Fin n → V) (y : Fin n → W),
      (∀ i j, B (x i) (y j) = if i = j then 1 else 0) → n ≤ d) :
    ∃ (n : ℕ) (x : Fin n → V) (y : Fin n → W), n ≤ d ∧
      (∀ i j, B (x i) (y j) = if i = j then 1 else 0) ∧
      ∀ v w, B v w = ∑ i, B v (y i) * B (x i) w := by
  classical
  let P (n : ℕ) := ∃ (x : Fin n → V) (y : Fin n → W),
    ∀ i j, B (x i) (y j) = if i = j then 1 else 0
  have base : P 0 := ⟨0,0,fun i => Fin.elim0 i⟩
  let n := Nat.findGreatest P d
  obtain ⟨x,y,h⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  refine ⟨n,x,y,bound n x y h,h,fun v w => ?_⟩
  let v' := v - ∑ i, B v (y i) • x i
  let w' := w - ∑ i, B (x i) w • y i
  have l (j) : B v' (y j) = 0 := by
    simp [v', map_sum, LinearMap.sum_apply, h]
  have r (i) : B (x i) w' = 0 := by
    simp [w', map_sum, h]
  have e : B v' w' = B v w - ∑ i, B v (y i) * B (x i) w := by
    calc
      _ = B v' w := by simp [w', map_sum, l]
      _ = _ := by simp [v', map_sum, LinearMap.sum_apply]
  by_contra ne
  have nz : B v' w' ≠ 0 := by rw [e]; exact sub_ne_zero.mpr ne
  let x' : Fin (n+1) → V := Fin.cons ((B v' w')⁻¹ • v') x
  let y' : Fin (n+1) → W := Fin.cons w' y
  have h' : ∀ i j, B (x' i) (y' j) = if i = j then 1 else 0 := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [x', y', h, l, r, nz, Ne.symm (Fin.succ_ne_zero _)]
  have bad : n + 1 ≤ n := Nat.le_findGreatest (bound _ x' y' h') (show P (n+1) from ⟨x',y',h'⟩)
  exact Nat.not_succ_le_self _ bad

end CatLib

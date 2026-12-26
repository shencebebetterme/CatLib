/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.BasedRing.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section
/-! # Elementary properties of based rings -/

noncomputable section

namespace Canon.IsBasedInvolution

open Module

variable {ι A : Type*} [Ring A] {b : Basis ι ℤ A} {σ : ι → ι}

/-- The linear extension of an involution of the index set. -/
abbrev starMap (b : Basis ι ℤ A) (σ : ι → ι) : A →ₗ[ℤ] A :=
  b.constr ℤ fun k => b (σ k)

theorem constr_constr (h : IsBasedInvolution b σ) (x : A) : starMap b σ (starMap b σ x) = x := by
  have key : (starMap b σ).comp (starMap b σ) = LinearMap.id :=
    b.ext fun i => by simp [h.involutive i]
  exact LinearMap.congr_fun key x

theorem constr_mul_rev (h : IsBasedInvolution b σ) (x y : A) :
    starMap b σ (x * y) = starMap b σ y * starMap b σ x := by
  have key : (LinearMap.mul ℤ A).compr₂ (starMap b σ) =
      (LinearMap.mul ℤ A).flip.compl₁₂ (starMap b σ) (starMap b σ) :=
    LinearMap.ext_basis b b fun i j => by simpa using h.constr_mul i j
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

theorem constr_one (h : IsBasedInvolution b σ) : starMap b σ 1 = 1 := by
  have key : ∀ x, starMap b σ 1 * x = x := fun x => by
    conv_lhs => rw [← h.constr_constr x]
    rw [← h.constr_mul_rev, mul_one, h.constr_constr]
  simpa using key 1

theorem repr_constr (h : IsBasedInvolution b σ) (x : A) (i : ι) :
    b.repr (starMap b σ x) (σ i) = b.repr x i := by
  classical
  have key : (b.coord (σ i)).comp (starMap b σ) = b.coord i :=
    b.ext fun j => by simp [Finsupp.single_apply, h.involutive.injective.eq_iff]
  simpa using LinearMap.congr_fun key x

/-- The involution fixes the set of basis elements occurring in `1`. -/
theorem repr_one_dual (h : IsBasedInvolution b σ) (i : ι) : b.repr 1 (σ i) = b.repr 1 i := by
  simpa [h.constr_one] using h.repr_constr 1 i

theorem unitTrace_constr (h : IsBasedInvolution b σ) (x : A) :
    unitTrace b (starMap b σ x) = unitTrace b x := by
  classical
  have key : (unitTrace b).comp (starMap b σ) = unitTrace b :=
    b.ext fun i => by simp [unitTrace_apply, h.repr_one_dual]
  exact LinearMap.congr_fun key x

/-- `τ` is a trace. -/
theorem unitTrace_mul_comm (h : IsBasedInvolution b σ) (x y : A) :
    unitTrace b (x * y) = unitTrace b (y * x) := by
  classical
  have key : (LinearMap.mul ℤ A).compr₂ (unitTrace b) =
      (LinearMap.mul ℤ A).flip.compr₂ (unitTrace b) := by
    refine LinearMap.ext_basis b b fun i j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply_apply, LinearMap.flip_apply,
      h.unitTrace_mul]
    have : i = σ j ↔ j = σ i :=
      ⟨fun hij => by rw [hij, h.involutive j], fun hij => by rw [hij, h.involutive i]⟩
    simp only [this]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

theorem repr_mul_eq_unitTrace (h : IsBasedInvolution b σ) (i j k : ι) :
    b.repr (b i * b j) k = unitTrace b (b i * b j * b (σ k)) :=
  (h.unitTrace_mul_dual _ _).symm

/-- Cyclic symmetry of the structure constants `c i j k*`. -/
theorem repr_mul_cyclic (h : IsBasedInvolution b σ) (i j k : ι) :
    b.repr (b i * b j) (σ k) = b.repr (b j * b k) (σ i) := by
  rw [h.repr_mul_eq_unitTrace, h.repr_mul_eq_unitTrace, h.involutive, h.involutive,
    h.unitTrace_mul_comm (b j * b k) (b i), mul_assoc]

/-- Left multiplication by the dual basis element is the transpose of left multiplication. -/
theorem repr_dual_mul (h : IsBasedInvolution b σ) (i j k : ι) :
    b.repr (b (σ i) * b k) j = b.repr (b i * b j) k := by
  rw [h.repr_mul_eq_unitTrace, h.repr_mul_eq_unitTrace, ← h.unitTrace_constr]
  simp only [h.constr_mul_rev, Basis.constr_basis, h.involutive i, h.involutive j]
  rw [← mul_assoc, h.unitTrace_mul_comm, mul_assoc]

end Canon.IsBasedInvolution

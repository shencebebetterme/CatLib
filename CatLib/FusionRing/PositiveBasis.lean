/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Rings with a positive integral basis (EGNO, Chapter 3) -/

@[expose] public section

namespace CatLib

open Module
open scoped BigOperators Classical

universe u v
variable {ι : Type u} {A : Type v} [Ring A]

/-- A ℤ₊-ring presentation on the existing ring `A`. The index type `ι` may be infinite.
Multiplication of basis vectors and the unit must have nonnegative coordinates. -/
structure PositiveBasis (ι : Type u) (A : Type v) [Ring A] where
  /-- The distinguished integral basis. -/
  basis : Basis ι ℤ A
  /-- The structure constants of this basis are nonnegative. -/
  mul_nonneg : ∀ i j k, 0 ≤ basis.repr (basis i * basis j) k
  /-- The coordinates of the ring identity are nonnegative. -/
  one_nonneg : ∀ i, 0 ≤ basis.repr 1 i

namespace PositiveBasis

variable (B : PositiveBasis ι A)

/-- EGNO's extra condition “unital” says that one of the distinguished vectors equals `1`. -/
def IsUnital : Prop := ∃ i, B.basis i = 1

/-- The coefficient of the output vector `k` in the ordered product of `i` and `j`. -/
noncomputable def coeff (i j k : ι) : ℤ := B.basis.repr (B.basis i * B.basis j) k

/-- EGNO's functional τ sums the coordinates supported on the basis vectors occurring in `1`. -/
noncomputable def tau : A →ₗ[ℤ] ℤ := by
  classical
  exact B.basis.constr ℤ (fun i => if B.basis.repr 1 i = 0 then 0 else 1)

/-- On a basis vector, τ detects membership in the support of the identity. -/
theorem tau_basis (i : ι) :
    B.tau (B.basis i) = if B.basis.repr 1 i = 0 then 0 else 1 := by
  classical
  simp [tau]

/-- Transitivity requires both left and right multiplication to reach each `k` from each `i`. -/
def IsTransitive : Prop :=
  ∀ i k, (∃ j, B.coeff i j k ≠ 0) ∧ (∃ j, B.coeff j i k ≠ 0)

/-- The Frobenius–Perron dimension on a finite basis, extended ℤ-linearly from the
complex spectral radii of its left multiplication matrices (3.3.3). -/
noncomputable def fpDim [Fintype ι] : A →ₗ[ℤ] ℝ := by
  classical
  exact B.basis.constr ℤ fun i =>
    (spectralRadius ℂ ((Algebra.leftMulMatrix B.basis (B.basis i)).map (Int.castRingHom ℂ))).toReal

/-- For a fusion ring, `globalFPDim` is the sum of squares of its simple dimensions (3.3.12). -/
noncomputable def globalFPDim [Fintype ι] : ℝ := ∑ i, B.fpDim (B.basis i) ^ 2

/-- Integrality in 3.5.5 requires every element of the ring to have integer FP dimension. -/
def IsIntegral [Fintype ι] : Prop := ∀ x : A, ∃ n : ℤ, B.fpDim x = (n : ℝ)

/-- Weak integrality in 3.5.5 requires the total FP dimension to be an integer. -/
def IsWeaklyIntegral [Fintype ι] : Prop := ∃ n : ℤ, B.globalFPDim = (n : ℝ)

/-- Summing squares of the integer dimensions of the basis proves weak integrality. -/
theorem IsIntegral.isWeaklyIntegral [Fintype ι] (h : B.IsIntegral) : B.IsWeaklyIntegral := by
  choose d hd using h
  refine ⟨∑ i, (d (B.basis i)) ^ 2, ?_⟩
  simp [globalFPDim, hd]

/-- A group grading is specified by the degree of each basis vector. Every output of a
product with nonzero coefficient has the product of the input degrees (3.5.1). -/
structure Grading (G : Type*) [Group G] where
  /-- Degree of the basis vector indexed by `i`. -/
  degree : ι → G
  /-- Multiplication respects degrees on the support of each basis product. -/
  mul_degree : ∀ i j k, B.coeff i j k ≠ 0 → degree k = degree i * degree j

/-- Faithfulness means that every group element occurs as the degree of a basis vector. -/
def Grading.IsFaithful {G : Type*} [Group G] (d : B.Grading G) : Prop :=
  Function.Surjective d.degree

end PositiveBasis

/-- The data of Definition 3.1.3 on an existing ring. The equivalence to the opposite ring
expresses reversal of products, and the basis permutation `dual` is involutive. -/
structure BasedDuality (ι : Type u) (A : Type v) [Ring A] extends PositiveBasis ι A where
  /-- Permutation indexing the dual basis elements. -/
  dual : Equiv.Perm ι
  /-- Taking the dual twice restores the index. -/
  dual_involutive : Function.Involutive dual
  /-- The integral linear extension of the duality reverses products. -/
  anti : A ≃+* Aᵐᵒᵖ
  /-- The ring anti-isomorphism acts on the specified basis by `dual`. -/
  anti_basis : ∀ i, (anti (basis i)).unop = basis (dual i)

/-- The τ-pairing of a based ring is the Kronecker pairing with the dual index (3.1.3). -/
structure BasedRingData (ι : Type u) (A : Type v) [Ring A] extends BasedDuality ι A where

  /-- The unit-support functional pairs each basis element with its dual. -/
  tau_mul : ∀ i j, toPositiveBasis.tau (basis i * basis j) =
    (if i = dual j then (1 : ℤ) else 0 : ℤ)

/-- In a weak based ring the τ-pairing with the dual of `i` has positive integer
weight `weight i` (§3.8). Ordinary based rings have all weights one. -/
structure WeakBasedRingData (ι : Type u) (A : Type v) [Ring A] extends BasedDuality ι A where
  /-- Weight of each basis index in the diagonal pairing. -/
  weight : ι → ℕ+
  /-- The pairing vanishes away from mutually dual indices. -/
  tau_mul : ∀ i j, toPositiveBasis.tau (basis i * basis j) =
    (if i = dual j then (weight i : ℤ) else 0)

/-- Every based ring has a weak based structure with constant weight one. -/
def BasedRingData.toWeak (B : BasedRingData ι A) : WeakBasedRingData ι A where
  toBasedDuality := B.toBasedDuality
  weight := fun _ => 1
  tau_mul := B.tau_mul

namespace BasedRingData

variable (B : BasedRingData ι A)

/-- Multifusion rings have finite distinguished basis (3.1.7). -/
def IsMultifusion (_B : BasedRingData ι A) : Prop := Finite ι

/-- Fusion rings have finite distinguished basis and the identity is one basis vector (3.1.7). -/
def IsFusion : Prop := B.IsMultifusion ∧ B.IsUnital

/-- Pairing with the dual basis vector on the right reads the `k`-th coordinate of any `x`. -/
theorem tau_mul_dual (x : A) (k : ι) :
    B.tau (x * B.basis (B.dual k)) = B.basis.repr x k := by
  have h : B.tau.comp (LinearMap.mulRight ℤ (B.basis (B.dual k))) = B.basis.coord k := by
    apply B.basis.ext
    intro i
    simp [B.tau_mul, B.dual_involutive k, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  exact DFunLike.congr_fun h x

/-- Pairing on the left reads the coordinate indexed by the dual of `i`. -/
theorem tau_basis_mul (i : ι) (x : A) :
    B.tau (B.basis i * x) = B.basis.repr x (B.dual i) := by
  have h : B.tau.comp (LinearMap.mulLeft ℤ (B.basis i)) = B.basis.coord (B.dual i) := by
    apply B.basis.ext
    intro j
    have e : i = B.dual j ↔ j = B.dual i := by
      constructor <;> rintro rfl <;> exact (B.dual_involutive _).symm
    simp [B.tau_mul, e, Module.Basis.coord_apply, Finsupp.single_apply]
  exact DFunLike.congr_fun h x

/-- Each nonzero coefficient of the identity is one (Proposition 3.1.4). -/
theorem unit_coeff_eq_one (k : ι) (hk : B.basis.repr 1 k ≠ 0) : B.basis.repr 1 k = 1 := by
  have h := B.tau_mul_dual 1 k
  rw [one_mul, B.tau_basis] at h
  split at h <;> omega

/-- The coefficient of the dual of `k` in `i*j` is cyclic in the three indices (3.1.6). -/
theorem coeff_cyclic (i j k : ι) : B.coeff i j (B.dual k) = B.coeff j k (B.dual i) := by
  change B.basis.repr (B.basis i * B.basis j) (B.dual k) = _
  rw [← B.tau_mul_dual, B.dual_involutive, mul_assoc, B.tau_basis_mul]
  rfl

/-- Basis indices in the smallest based subring that contains all indices in `s`. -/
inductive Generated (s : Set ι) : ι → Prop where
  /-- The generators belong to their closure. -/
  | of_mem {i} : i ∈ s → Generated s i
  /-- The entire support of the unit belongs to every unital subring. -/
  | unit {i} : B.basis.repr 1 i ≠ 0 → Generated s i
  /-- A based subring is closed under duality. -/
  | dual {i} : Generated s i → Generated s (B.dual i)
  /-- A based subring contains each constituent of a product of two of its basis vectors. -/
  | mul {i j k} : Generated s i → Generated s j → B.coeff i j k ≠ 0 → Generated s k

/-- Basis of the adjoint subring of the subring with basis `s` (3.6.1). -/
def adjointSupport (s : Set ι) : Set ι :=
  B.Generated {k | ∃ i ∈ s, B.coeff i (B.dual i) k ≠ 0}

/-- The upper central series starts with the full basis and iterates the adjoint construction. -/
def upperCentralSeries : ℕ → Set ι
  | 0 => Set.univ
  | n + 1 => B.adjointSupport (upperCentralSeries n)

/-- A unital based ring is nilpotent if its upper central series reaches ℤ·1 (3.6.8). -/
def IsNilpotent : Prop :=
  B.IsUnital ∧ ∃ n, B.upperCentralSeries n = {i | B.basis i = 1}

/-- For a commutative based ring, the commutator of the based subring on `s` is generated
by those `i` whose product with their dual has support in `s` (3.6.9). -/
def commutatorSupport (s : Set ι) : Set ι :=
  B.Generated {i | ∀ k, B.coeff i (B.dual i) k ≠ 0 → k ∈ s}

end BasedRingData

end CatLib

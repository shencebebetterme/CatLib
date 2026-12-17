/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.BasedExamples

/-! # Regular elements of positive rings and modules (§§3.3–3.4)

Coordinates in the distinguished integral basis identify the real scalar extension of a
finite-rank group with a space of real-valued functions on its basis indices.
-/

@[expose] public section
noncomputable section

namespace CatLib

open scoped BigOperators
variable {ι A κ M : Type*} [Ring A] [Fintype ι]

/-- A regular element of the positive ring with basis `B` is specified by its real coordinates
`r`. It is nonzero, and left and right multiplication by every `a` act on it by `FPdim(a)`.
Proposition 3.3.6 supplies existence and a positive normalization under the book's hypotheses. -/
def PositiveBasis.IsRegularElement (B : PositiveBasis ι A) (r : ι → ℝ) : Prop :=
  r ≠ 0 ∧ ∀ (a : A) (i : ι),
    (∑ j, (B.basis.repr (a * B.basis j) i : ℝ) * r j) = B.fpDim a * r i ∧
    (∑ j, (B.basis.repr (B.basis j * a) i : ℝ) * r j) = B.fpDim a * r i

/-- A positive regular vector of the module with basis `N` has strictly positive coordinates
and is a simultaneous eigenvector for the action of each `a`, with eigenvalue `B.fpDim a`.
Its `i`-th coordinate is the Frobenius–Perron dimension of the basis object `i` in §3.4.5. -/
structure PositiveModuleBasis.RegularElement {B : PositiveBasis ι A} [AddCommGroup M] [Module A M]
    [Fintype κ] (N : PositiveModuleBasis B κ M) where
  /-- Frobenius–Perron dimensions of the distinguished module basis in this normalization. -/
  dim : κ → ℝ
  /-- The common eigenvector is nonzero, even if the index type has not been assumed inhabited. -/
  nonzero : dim ≠ 0
  /-- All basis dimensions are strictly positive. -/
  positive (i : κ) : 0 < dim i
  /-- Coordinates of the left action of `a` on the regular vector. -/
  action (a : A) (i : κ) :
    (∑ j, (N.basis.repr (a • N.basis j) i : ℝ) * dim j) = B.fpDim a * dim i

/-- Multiplying every coordinate of the regular vector `r` by a common positive
scalar `t` changes its normalization and preserves its defining eigenvalue equations. -/
def PositiveModuleBasis.RegularElement.rescale {B : PositiveBasis ι A} [AddCommGroup M] [Module A M]
    [Fintype κ] {N : PositiveModuleBasis B κ M} (r : N.RegularElement) (t : ℝ) (ht : 0 < t) :
    N.RegularElement where
  dim i := r.dim i * t
  nonzero h := r.nonzero (funext fun i => (mul_eq_zero.mp (congrFun h i)).resolve_right ht.ne')
  positive i := mul_pos (r.positive i) ht
  action a i := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, r.action]

end CatLib

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:23:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Multiplication
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Projection to degree zero in a nonnegatively graded bialgebra

The bialgebra projection used in EGNO 8.25.5 follows from homogeneity
of the counit and coproduct. Degrees and homogeneous pieces may be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra DirectSum TensorProduct
open scoped TensorProduct
variable {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    (d : ℕ → Submodule k A) [GradedAlgebra d]

/-- Total degree n in the tensor-product grading. -/
def tensorDegree (n : ℕ) : Submodule k (A ⊗[k] A) :=
  Submodule.span k {t | ∃ p q : ℕ, p + q = n ∧
    ∃ x ∈ d p, ∃ y ∈ d q, t = x ⊗ₜ[k] y}

/-- The degree-zero algebra endomorphism. -/
def gradeZeroAlg : A →ₐ[k] A :=
  AlgHom.ofLinearMap (GradedAlgebra.proj d 0) (map_one (GradedRing.projZeroRingHom d))
    (map_mul (GradedRing.projZeroRingHom d))

theorem gradeZero_same {x : A} (hx : x ∈ d 0) : gradeZeroAlg d x = x :=
  decompose_of_mem_same d hx

theorem gradeZero_other {n : ℕ} (hn : n ≠ 0) {x : A} (hx : x ∈ d n) : gradeZeroAlg d x = 0 :=
  decompose_of_mem_ne d hx hn

private theorem tensorProjection {n : ℕ} {t : A ⊗[k] A} (ht : t ∈ tensorDegree d n) :
    TensorProduct.map (gradeZeroAlg d).toLinearMap (gradeZeroAlg d).toLinearMap t =
      if n = 0 then t else 0 := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p,q,rfl,x,hx,y,hy,rfl⟩ := ht
    rw [TensorProduct.map_tmul]
    by_cases hp : p = 0
    · subst p
      by_cases hq : q = 0
      · subst q
        simp [gradeZero_same d hx, gradeZero_same d hy]
      · simp [hq, gradeZero_other d hq hy]
    · simp [hp, gradeZero_other d hp hx]
  | zero => simp
  | add a b ha hb ea eb => split_ifs at * <;> simp [ea,eb]
  | smul r a ha ea => split_ifs at * <;> simp [ea]

/-- Homogeneity makes degree zero a bialgebra projection. -/
def gradeZeroBialg
    (hε : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ d n, counit (R := k) x = 0)
    (hΔ : ∀ n : ℕ, ∀ x ∈ d n, comul (R := k) x ∈ tensorDegree d n) : A →ₐc[k] A :=
  BialgHom.ofAlgHom (gradeZeroAlg d) (by
    ext x
    change counit (R := k) (gradeZeroAlg d x) = counit x
    induction x using Decomposition.inductionOn d with
    | zero => simp
    | homogeneous x =>
      rename_i n
      by_cases hn : n = 0
      · subst n; rw [gradeZero_same d x.property]
      · rw [gradeZero_other d hn x.property, map_zero, hε n hn x x.property]
    | add a b ha hb => simp [ha,hb]) (by
    ext x
    change TensorProduct.map (gradeZeroAlg d).toLinearMap (gradeZeroAlg d).toLinearMap (comul x) =
      comul (gradeZeroAlg d x)
    induction x using Decomposition.inductionOn d with
    | zero => simp
    | homogeneous x =>
      rename_i n
      rw [tensorProjection d (hΔ n x x.property)]
      by_cases hn : n = 0
      · subst n; rw [ite_eq_left rfl, gradeZero_same d x.property]
      · rw [ite_eq_right hn, gradeZero_other d hn x.property, map_zero]
    | add a b ha hb => simp [ha,hb])

end CatLib.RadfordBiproduct


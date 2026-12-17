/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Incidence

/-! # Reconstruction from the internal end

A nonnegative integral Gram factor with no zero columns is determined up to
column permutation as soon as one such factor has an integral left inverse.
This applies to all ten action profiles.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions

open Matrix

namespace Model

variable (r : Model)

/-- Applying a generator on the left to a cyclic vector can be expanded
using the right multiplication table, then acting on the root. -/
private def stepEntry (v : Fin 24) (c : Color) (j : Fin r.rank) : Prop :=
  weighted (fun z => r.triple.paths (word z) j r.root) (word v) (generator c) =
    r.triple.paths (c :: word v) j r.root

private instance (v : Fin 24) (c : Color) (j : Fin r.rank) :
    Decidable (r.stepEntry v c j) := by unfold stepEntry; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem step (v : Fin 24) (c : Color) (j : Fin r.rank) : r.stepEntry v c j := by
  revert v c j
  cases r <;> decide +kernel

private theorem multiply (v : Fin 24) (c : Color) (j : Fin r.rank) :
    ∑ l, (r.triple.N c j l : ℤ) * r.incidence v l =
      ∑ z, (rank24.paths (word v) (generator c) z : ℤ) * r.incidence z j := by
  have h := r.step v c j
  unfold stepEntry at h
  rw [weighted_eq, ← Triple.product_apply] at h
  change _ = (r.triple.N c * r.triple.product (word v)) j r.root at h
  rw [Matrix.mul_apply] at h
  simp only [Triple.product_apply] at h
  simpa only [Nat.cast_sum, Nat.cast_mul, incidence, Matrix.of_apply] using
    congrArg (Nat.cast : ℕ → ℤ) h.symm

/-- The action on all translates of the root determines the three matrices
because the translate multiplicities have a left inverse. -/
theorem recover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Fin 24 → Matrix ι ι ℤ) (base : R 0 = 1)
    (rule : ∀ v c, R v * R (generator c) =
      R (rank24.mate c v) +
        if rank24.height (rank24.mate c v) < rank24.height v then R v else 0)
    (m : ι) (e : Fin r.rank ≃ ι)
    (he : ∀ v j, R v (e j) m = r.incidence v j)
    (c : Color) (i j : Fin r.rank) :
    R (generator c) (e i) (e j) = (r.triple.N c i j : ℤ) := by
  let A : Matrix (Fin r.rank) (Fin r.rank) ℤ := Matrix.of fun i j => R (generator c) (e i) (e j)
  let B : Matrix (Fin r.rank) (Fin r.rank) ℤ := Matrix.of fun i j => (r.triple.N c i j : ℤ)
  have comm : r.incidence * Aᵀ = r.incidence * Bᵀ := by
    ext v t
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [transpose_apply, A, B, Matrix.of_apply, mul_comm (r.incidence v _)]
    rw [r.multiply]
    have expand : R (generator c) * R v =
        ∑ z, (rank24.paths (word v) (generator c) z : ℤ) • R z := by
      rw [← Regular.expand R rule, Regular.act_word R base rule]
    have entry := congrArg (fun M : Matrix ι ι ℤ => M (e t) m) expand
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, he] at entry
    rw [← e.sum_comp] at entry
    simp only [he] at entry
    exact entry
  have h : Aᵀ = Bᵀ := by
    simpa only [← Matrix.mul_assoc, r.extraction_left, Matrix.one_mul] using
      congrArg (fun M => r.extraction * M) comm
  exact congrArg (fun M : Matrix (Fin r.rank) (Fin r.rank) ℤ => M j i) h

end Model

end CatLib.MoritaClassification.Actions

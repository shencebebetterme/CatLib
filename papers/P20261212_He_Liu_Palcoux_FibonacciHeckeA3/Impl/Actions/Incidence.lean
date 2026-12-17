/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralGram
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Profiles

/-! # Free-module Gram factorizations for the full action table

Each of the ten internal ends in Theorem 6.1 gives a Gram matrix by taking
the coefficient of that object against the product `Yᵥ* Yw`. The model
incidence matrices give integral factorizations with integral left inverses.
Consequently the internal end profile alone suffices to determine the rank.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions

open Matrix

/-- Sum over paths in the regular action, weighting their final vertex by
its multiplicity in the internal end. -/
def weighted (a : Fin 24 → ℕ) : List Color → Fin 24 → ℕ
  | [], i => a i
  | c :: u, i => weighted a u (rank24.mate c i) +
      if rank24.height (rank24.mate c i) < rank24.height i then weighted a u i else 0

theorem weighted_eq (a : Fin 24 → ℕ) (u : List Color) (i : Fin 24) :
    weighted a u i = ∑ j, rank24.paths u i j * a j := by
  induction u generalizing i with
  | nil => simp [weighted, Triple.paths, ite_mul]
  | cons c u ih =>
    by_cases h : rank24.height (rank24.mate c i) < rank24.height i <;>
      simp [weighted, Triple.paths, h, ih, add_mul, Finset.sum_add_distrib]

namespace Model

variable (r : Model)

/-- The Gram matrix for the 24 free modules, as predicted by the adjunction. -/
def gram : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of fun v w =>
  (weighted r.profile ((word v).reverse ++ word w) 0 : ℤ)

def root (s : Model) : Fin s.rank := ⟨0, by cases s <;> decide⟩

/-- The rows give the simple multiplicities of the translates of vertex zero. -/
def incidence : Matrix (Fin 24) (Fin r.rank) ℤ := Matrix.of fun v i =>
  (r.triple.paths (word v) i r.root : ℤ)

/-- For each simple choose a free module containing it with multiplicity one. -/
def pivot : (s : Model) → Fin s.rank → Fin 24
  | .r2 => ![0,1]
  | .r4 => ![0,1,2,4]
  | .r6 => ![0,1,2,6,4,9]
  | .r8 => ![0,1,3,5,7,12,10,15]
  | .r8' => ![0,2,1,4,6,9,14,17]
  | .r10 => ![0,1,2,3,6,5,4,7,9,10]
  | .r12 => ![0,1,2,6,4,8,9,13,11,16,18,20]
  | .r16 => ![0,1,2,3,4,5,8,7,11,12,13,10,18,15,16,20]
  | .r16' => ![0,3,2,1,7,5,4,6,10,12,9,14,15,19,17,21]
  | .r24 => ![0,1,2,3,6,5,4,8,7,9,14,12,11,13,10,17,19,15,18,16,22,21,20,23]

/-- In four of the actions one additional simple summand must be removed
from some pivots. Each pair lists a vertex and the row to subtract. -/
def corrections : Model → List (ℕ × Fin 24)
  | .r4 => [(3,2)]
  | .r10 => [(9,7)]
  | .r16 => [(4,2),(8,8),(12,13),(15,16)]
  | .r16' => [(4,3),(8,5),(12,12),(15,19)]
  | _ => []

def extraction : Matrix (Fin r.rank) (Fin 24) ℤ := Matrix.of fun i j =>
  (if r.pivot i = j then 1 else 0) - if (i.val, j) ∈ r.corrections then 1 else 0

private def gramEntry (v w : Fin 24) : Prop :=
  r.gram v w = ((List.finRange r.rank).map fun j => r.incidence v j * r.incidence w j).sum

private instance (v w : Fin 24) : Decidable (r.gramEntry v w) := by
  unfold gramEntry
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem gram_factor : r.gram = r.incidence * r.incidenceᵀ := by
  ext v w
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  have cert : ∀ v w, r.gramEntry v w := by cases r <;> decide +kernel
  exact cert v w

private def extractEntry (i j : Fin r.rank) : Prop :=
  ((List.finRange 24).map fun v => r.extraction i v * r.incidence v j).sum =
    if i = j then 1 else 0

private instance (i j : Fin r.rank) : Decidable (r.extractEntry i j) := by
  unfold extractEntry
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem extraction_left : r.extraction * r.incidence = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_def]
  change r.extractEntry i j
  revert i j
  cases r <;> decide +kernel

theorem card_of_gram {ι : Type*} [Fintype ι] (F : Matrix (Fin 24) ι ℤ)
    (h : F * Fᵀ = r.gram) (dom : ∀ j, ∃ i, F i j ≠ 0) : Fintype.card ι = r.rank :=
  (IntegralGram.card F r.incidence r.extraction (h.trans r.gram_factor)
    r.extraction_left dom).trans (Fintype.card_fin _)

end Model

end CatLib.MoritaClassification.Actions

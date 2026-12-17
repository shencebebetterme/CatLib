/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:32:44 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Computing matrix rank from equivalence classes of orthogonal columns -/

@[expose] public section
noncomputable section
namespace CatLib
open Module LinearMap
variable {k : Type*} [Field k]
variable {ι j c : Type*} [Fintype ι] [Fintype j] [Fintype c]

/-- A finite weighted pairing of coordinates after reindexing the second argument. -/
def weightedCoordinateForm (w : ι → k) (d : ι → ι) : LinearMap.BilinForm k (ι → k) :=
  LinearMap.mk₂ k (fun f g => ∑ i, w i * (f i * g (d i)))
    (by intros; simp [add_mul, mul_add, Finset.sum_add_distrib])
    (by intro a f g; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intro a f g; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring)

omit [Fintype ι] in
/-- If a matrix is constant on labeled groups of columns and different groups are exactly
the orthogonal pairs, then its rank counts the groups. Symmetry of the form is unnecessary. -/
theorem rank_eq_card_of_column_pairing (A : Matrix ι j k) (B : LinearMap.BilinForm k (ι → k))
    (q : j → c) (hq : Function.Surjective q)
    (same : ∀ i l, q i = q l → A.col i = A.col l)
    (pair : ∀ i l, B (A.col i) (A.col l) = 0 ↔ q i ≠ q l) : A.rank = Fintype.card c := by
  classical
  let s (x : c) := (hq x).choose
  have hs (x : c) : q (s x) = x := (hq x).choose_spec
  let v (x : c) := A.col (s x)
  have range : Set.range A.col = Set.range v := by
    ext f
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨q i, same _ _ (hs _)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨s x,rfl⟩
  have li : LinearIndependent k v := LinearMap.BilinForm.linearIndependent_of_iIsOrtho
    (fun i l h => (pair (s i) (s l)).mpr (by simpa only [hs] using h))
    (fun i z => ((pair (s i) (s i)).mp z) rfl)
  rw [Matrix.rank_eq_finrank_span_cols, range, finrank_span_eq_card li]

end CatLib

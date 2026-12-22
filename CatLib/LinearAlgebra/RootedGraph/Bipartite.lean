/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:01:07 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Tails

/-! # Computing a bipartite graph index from the two incidence maps -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Matrix Finset
open scoped Classical
variable {G : RootedGraph} {ι κ : Type*} {N : ι → κ → ℕ}

/-- The two vertex sets and edge counts of a bipartite multigraph.
The distinguished vertex can belong to either set. -/
structure Bipartite (G : RootedGraph) {ι κ : Type*} (N : ι → κ → ℕ) where
  label : ι ⊕ κ ≃ G.V
  left : ∀ i j, G.adj (label (.inl i)) (label (.inl j)) = 0
  right : ∀ i j, G.adj (label (.inr i)) (label (.inr j)) = 0
  edges : ∀ i j, G.adj (label (.inl i)) (label (.inr j)) = N i j

namespace Bipartite
variable [Fintype ι] [Fintype κ] (B : Bipartite G N)
local notation "R" => G.perron.r
local notation "u" => fun i => G.perron.v (B.label (Sum.inl i))
local notation "v" => fun j => G.perron.v (B.label (Sum.inr j))

theorem left_sum (i : ι) : ∑ j, (N i j : ℝ) * (v) j = R * (u) i := by
  have h := congrFun G.perron.eigen (B.label (.inl i))
  rw [mulVec,dotProduct,← Equiv.sum_comp B.label,Fintype.sum_sum_type] at h
  simpa [B.left,B.edges] using h

theorem right_sum (j : κ) : ∑ i, (N i j : ℝ) * (u) i = R * (v) j := by
  have e (i : ι) : G.adj (B.label (.inr j)) (B.label (.inl i)) = N i j :=
    (G.symm.apply _ _).trans (B.edges i j)
  have h := congrFun G.perron.eigen (B.label (.inr j))
  rw [mulVec,dotProduct,← Equiv.sum_comp B.label,Fintype.sum_sum_type] at h
  simpa [B.right,e] using h

include B in
/-- Only one side needs positive weights. The two maps may have
different normalizations. -/
theorem index_eq [Nonempty ι] {d : ι → ℝ} {w : κ → ℝ} {a : ℝ} (pos : ∀ i, 0 < d i)
    (f : ∀ i, ∑ j, (N i j : ℝ)*w j = d i * a)
    (g : ∀ j, ∑ i, (N i j : ℝ)*d i = w j) :
    (a:ℂ) = G.index := by
  have h : 0 < ∑ i, d i * (u) i :=
    sum_pos (fun i _ => mul_pos (pos i) (G.perron.pos _)) univ_nonempty
  suffices a = R^2 by rw [this,Complex.ofReal_pow]; rfl
  apply mul_left_cancel₀ h.ne'
  calc
    _ = ∑ i, (∑ j, (N i j : ℝ)*w j) * (u) i := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [f]; ring
    _ = ∑ j, w j * (R * (v) j) := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← B.right_sum,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = ∑ i, d i * R * (R * (u) i) := by
      simp_rw [← g,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← B.left_sum,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring

end Bipartite
end CatLib.RootedGraph

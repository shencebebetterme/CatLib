/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:09:32 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Cutoff
public import CatLib.FusionCategory.Dimension.GraphIndex

/-! # An explicit obstruction to graph indices in fusion categories -/

@[expose] public section
namespace CatLib
open Finset CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace RootedGraph

/-- Input is just the table of multiplicities, with no spectral data.
The extra two accommodate the first new edge and all internal tail vertices. -/
def adjacencyCutoff {ι : Type*} [Fintype ι] (A : ι → ι → ℕ) : ℕ :=
  tailCutoff (Fintype.card ι) (2 + ∑ i, ∑ j, A i j)

theorem adjacency_bounds (G : RootedGraph) (A : G.V → G.V → ℕ)
    (nat : ∀ i j, G.adj i j = A i j) :
    2 ≤ ((2 + ∑ i, ∑ j, A i j : ℕ) : ℝ) ∧
    ∀ i, G.sizeAt i ≤ ((2 + ∑ i, ∑ j, A i j : ℕ) : ℝ) := by
  push_cast
  refine ⟨le_add_of_nonneg_right (by positivity),fun i => ?_⟩
  rw [sizeAt,add_comm]
  simp_rw [nat]
  exact add_le_add (by split <;> norm_num)
    (single_le_sum (f := fun i => ∑ j, (A i j : ℝ)) (fun _ _ => by positivity) (mem_univ i))

open IntermediateField
open scoped IntermediateField

theorem adjacency_alternative (G : RootedGraph) (A : G.V → G.V → ℕ)
    (nat : ∀ i j, G.adj i j = A i j) {n : ℕ} (large : adjacencyCutoff A ≤ n) :
    let T := G.tail n
    (IsAD T ∧ ∀ z ∈ spectrum ℂ (T.adj.map Complex.ofReal),
      ∃ q : ℂ, IsOfFinOrder q ∧ z = q + q⁻¹) ∨
    (2 < T.perron.r ∧ ¬ IsAbelianGalois ℚ ℚ⟮T.index⟯) :=
  G.effective_alternative (G.adjacency_bounds A nat).1 (G.adjacency_bounds A nat).2 large

end RootedGraph

/-- The effective categorical obstruction in Theorem 1.0.3. -/
theorem FusionCategory.effective_graph_exclusion (G : RootedGraph) (A : G.V → G.V → ℕ)
    (nat : ∀ i j, G.adj i j = A i j) {n : ℕ} (large : RootedGraph.adjacencyCutoff A ≤ n) :
    (G.tail n).IsAD ∨ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (C : Type*) [Category.{0} C] [FusionCategory k C] (X : C),
      (fusionFPDim k X : ℂ) ≠ (G.tail n).index := by
  rcases G.adjacency_alternative A nat large with h | h
  · exact .inl h.1
  right
  intro k _ _ _ C _ _ X e
  apply h.2
  apply (G.tail n).cyclotomic_iff.mp
  rw [← e]
  exact FusionCategory.fp_cyclotomic k X
end CatLib

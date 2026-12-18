/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:15:46 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Extension

/-! # Cyclotomic obstruction along an attached path -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Filter SpectralOutliers
universe u
variable (G : RootedGraph.{u})

/-- A bound on the degree with the next edge already counted at the tip. -/
def sizeAt (i : G.V) := (∑ j, G.adj i j) + if i = G.tip then 1 else 0

theorem sizeAt_grow : G.grow.sizeAt none = 2 ∧
    ∀ i : G.V, G.grow.sizeAt (some i) = G.sizeAt i := by
  constructor
  · unfold sizeAt
    rw [ite_eq_left (show (none : Option G.V) = G.grow.tip from rfl)]
    change (∑ j : Option G.V, G.extended none j) + 1 = 2
    norm_num [Fintype.sum_option,extended]
  · intro i
    unfold sizeAt
    rw [ite_eq_right (show (some i : Option G.V) ≠ G.grow.tip from Option.some_ne_none _)]
    change (∑ j : Option G.V, G.extended (some i) j) + 0 = G.sizeAt i
    simp [Fintype.sum_option,extended,sizeAt,add_comm]

theorem uniform : ∃ B : ℝ, ∀ n, ∃ s : Finset (G.tail n).V,
    s.card ≤ Fintype.card G.V ∧ (∀ i, (G.tail n).sizeAt i ≤ B) ∧
      ∀ i ∉ s, (G.tail n).sizeAt i ≤ 2 := by
  let B := 2 + ∑ i, G.sizeAt i
  have pos (i : G.V) : 0 ≤ G.sizeAt i := add_nonneg
    (sum_nonneg (fun j _ => G.nn i j)) (by split <;> norm_num)
  have bd : 2 ≤ B := le_add_of_nonneg_right (sum_nonneg fun i _ => pos i)
  refine ⟨B,fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨univ,le_of_eq (card_univ),fun i => ?_,fun i hi => (hi (mem_univ _)).elim⟩
    exact (single_le_sum (fun j _ => pos j) (mem_univ i)).trans (le_add_of_nonneg_left (by norm_num))
  | succ n ih =>
    rw [G.tail_succ]
    obtain ⟨s,k,all,low⟩ := ih
    obtain ⟨head,old⟩ := (G.tail n).sizeAt_grow
    refine ⟨s.image some,card_image_le.trans k,?_,?_⟩
    · rintro (_|i)
      · exact head.le.trans bd
      · exact (old i).le.trans (all i)
    · rintro (_|i) hi
      · exact head.le
      · exact (old i).le.trans (low i fun mem => hi (mem_image_of_mem _ mem))

/-- The index parameter is the square of the largest adjacency eigenvalue. -/
def index : ℂ := (G.perron.r : ℂ) ^ 2

theorem index_injective : Function.Injective (fun n => (G.tail n).index) := by
  have p : StrictMono (fun n => (G.tail n).perron.r ^ 2) := fun i j ij =>
    pow_lt_pow_left₀ (G.strictMono ij) (G.tail i).perron.nonneg (by decide)
  intro i j h
  apply p.injective
  simpa only [index,← Complex.ofReal_pow,Complex.ofReal_inj] using h

/-- For a fixed rooted graph, only finitely many path lengths give
a cyclotomic index strictly greater than four. -/
theorem finite_large :
    {n : ℕ | 2 < (G.tail n).perron.r ∧ IsCyclotomicInteger (G.tail n).index}.Finite := by
  obtain ⟨B,u⟩ := G.uniform
  obtain ⟨S,fs,h⟩ := finite_squares.{u} (by norm_num : (0:ℝ) < 2) B (Fintype.card G.V)
  apply (fs.preimage G.index_injective.injOn).subset
  rintro n ⟨big,cyc⟩
  obtain ⟨s,k,all,low⟩ := u n
  let T := G.tail n
  have le (i : T.V) : ∑ j, T.adj i j ≤ T.sizeAt i :=
    le_add_of_nonneg_right (by split <;> norm_num)
  exact h T.adj T.nat T.symm (fun i => (le i).trans (all i)) s k
    (fun i hi => (le i).trans (low i hi)) T.perron.r T.perron.v T.perron_ne T.perron.eigen
    (pow_lt_pow_left₀ big (by norm_num) (by decide)) cyc

/-- A single supercritical extension suffices to exclude every sufficiently
long extension from cyclotomicity. -/
theorem eventually_noncyclotomic (n : ℕ) (big : 2 < (G.tail n).perron.r) :
    ∀ᶠ k in atTop, ¬ IsCyclotomicInteger (G.tail k).index := by
  filter_upwards [eventually_ge_atTop n,G.finite_large.eventually_cofinite_notMem.filter_mono
    atTop_le_cofinite] with k hk h
  exact fun cyc => h ⟨big.trans_le (G.strictMono.monotone hk),cyc⟩

end CatLib.RootedGraph

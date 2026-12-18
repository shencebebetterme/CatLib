/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:17:10 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Tails

/-! # Deleting the root of a graph with a long path -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable (G : RootedGraph.{u})

/-- A single edge incident to i, with other endpoint j. -/
structure Leaf (i j : G.V) : Prop where
  edge : G.adj i j = 1
  only : ∀ k, 0 < G.adj i k → k = j

theorem Leaf.ne {G : RootedGraph.{u}} {i j : G.V} (h : G.Leaf i j) : j ≠ i := by
  rintro rfl
  exact zero_ne_one ((G.diag _).symm.trans h.edge)

/-- Remove a terminal vertex, moving the root to its only neighbor. -/
def peel {a : G.V} (h : G.Leaf G.tip a) : RootedGraph.{u} where
  V := {i : G.V // i ≠ G.tip}
  tip := ⟨a,h.ne⟩
  adj := G.adj.submatrix Subtype.val Subtype.val
  nat i j := G.nat _ _
  symm := G.symm.submatrix _
  diag i := G.diag _
  connected := by
    intro P root step i
    suffices ∀ j : G.V, ∀ ne : j ≠ G.tip, P ⟨j,ne⟩ from this i.val i.property
    apply G.connected
    · exact fun ne => (ne rfl).elim
    · intro j k hj e nk
      by_cases nj : j = G.tip
      · subst j
        obtain rfl := h.only k e
        exact root
      exact step ⟨j,nj⟩ ⟨k,nk⟩ (hj nj) e

/-- Rooted path diagrams and rooted D diagrams, by peeling their long arm.
The terminal fork alone is a path on three vertices. -/
inductive IsAD : RootedGraph.{u} → Prop
  | single (G : RootedGraph.{u}) (one : ∀ i : G.V, i = G.tip) : IsAD G
  | fork (G : RootedGraph.{u}) (a b : G.V) (ne : a ≠ b) (ha : G.Leaf a G.tip) (hb : G.Leaf b G.tip)
      (all : ∀ i : G.V, i = G.tip ∨ i = a ∨ i = b) : IsAD G
  | path (G : RootedGraph.{u}) (a : G.V) (h : G.Leaf G.tip a) (tail : IsAD (G.peel h)) : IsAD G

/-- A positive test vector with a sharper inequality at the attachment point. -/
def Test (q : ℝ) : Prop := ∃ v : G.V → ℝ, (∀ i, 0 < v i) ∧
    (∀ i, (G.adj *ᵥ v) i ≤ 2 * v i) ∧ (G.adj *ᵥ v) G.tip ≤ q * v G.tip

theorem test_two (h : G.perron.r ≤ 2) : G.Test 2 := by
  have e (i : G.V) : (G.adj *ᵥ G.perron.v) i ≤ 2 * G.perron.v i := by
    rw [G.perron.eigen]
    exact mul_le_mul_of_nonneg_right h (G.perron.pos _).le
  exact ⟨G.perron.v,G.perron.pos,e,e _⟩

theorem test_pull {q : ℝ} (pos : 0 < q) (h : G.grow.Test q) :
    G.Test (2 - 1/q) := by
  obtain ⟨v,hv,e,t⟩ := h
  let w (i : G.V) := v (some i)
  have le (i : G.V) : (if i = G.tip then v none else 0) + (G.adj *ᵥ w) i ≤ 2 * w i :=
    (G.grow_old v i).symm.le.trans (e (some i))
  refine ⟨w,fun i => hv (some i),fun i =>
    (le_add_of_nonneg_left (by split; exact (hv none).le; exact le_rfl)).trans (le i),?_⟩
  have eq : w G.tip ≤ q * v none := (G.grow_head v).symm.le.trans t
  have upper := le G.tip
  simp only [ite_true] at upper
  rw [sub_mul,div_mul_eq_mul_div,one_mul]
  linarith [(div_le_iff₀ pos).mpr (eq.trans_eq (mul_comm _ _))]

/-- Six added vertices leave at most 8/7 at the old root. -/
theorem test_six (h : (G.tail 6).perron.r ≤ 2) : G.Test (8/7) := by
  have p := (G.tail 6).test_two h
  change G.grow.grow.grow.grow.grow.grow.Test 2 at p
  have h1 := test_pull _ (by norm_num) p
  have h2 := test_pull _ (by norm_num) h1
  have h3 := test_pull _ (by norm_num) h2
  have h4 := test_pull _ (by norm_num) h3
  have h5 := test_pull _ (by norm_num) h4
  have h6 := test_pull _ (by norm_num) h5
  norm_num at h6
  exact h6

theorem peel_sum {a : G.V} (h : G.Leaf G.tip a) (x : G.V → ℝ)
    (i : (G.peel h).V) :
    G.adj i.val G.tip * x G.tip + ((G.peel h).adj *ᵥ fun j => x j.val) i =
      (G.adj *ᵥ x) i.val := by
  change _ + (∑ j : {j : G.V // j ≠ G.tip}, G.adj i.val j.val * x j.val) =
    ∑ j, G.adj i.val j * x j
  have e := Fintype.sum_subtype_add_sum_subtype (· = G.tip) (fun j => G.adj i.val j * x j)
  convert e using 2
  all_goals simp [(default : {j : G.V // j = G.tip}).property]

theorem peel_test {a : G.V} (h : G.Leaf G.tip a) (p : G.Test (8/7)) :
    (G.peel h).Test (8/7) := by
  obtain ⟨x,pos,e,t⟩ := p
  refine ⟨fun i => x i.val,fun i => pos _,fun i =>
    (le_add_of_nonneg_left (mul_nonneg (G.nn _ _) (pos _).le)).trans
      ((G.peel_sum h x i).le.trans (e _)),?_⟩
  have upper := (G.peel_sum h x (G.peel h).tip).le.trans (e _)
  have le : G.adj G.tip a * x a ≤ (8/7) * x G.tip :=
    (single_le_sum (fun i _ => mul_nonneg (G.nn G.tip i) (pos i).le) (mem_univ a)).trans t
  rw [h.edge] at le
  rw [G.flip,show G.adj G.tip (G.peel h).tip.val = 1 from h.edge] at upper
  change _ ≤ (8/7) * x a
  change 1 * x G.tip + _ ≤ 2 * x a at upper
  linarith [pos a]

end CatLib.RootedGraph

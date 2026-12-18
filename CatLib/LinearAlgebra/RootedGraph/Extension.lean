/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:14:36 +08:00
-/
module

public import CatLib.LinearAlgebra.CyclotomicSpectrum

/-! # Perron roots under extension by a path -/

@[expose] public section
noncomputable section
namespace CatLib
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
open SpectralOutliers

/-- A finite connected loopless rooted multigraph in adjacency coordinates.
The last field expresses reachability from the root by induction. -/
structure RootedGraph where
  V : Type u
  [finite : Fintype V]
  tip : V
  adj : Matrix V V ℝ
  nat : NaturalEntries adj
  symm : adj.IsSymm
  diag : ∀ i, adj i i = 0
  connected : ∀ P : V → Prop, P tip → (∀ i j, P i → 0 < adj i j → P j) → ∀ i, P i

attribute [instance] RootedGraph.finite

namespace RootedGraph
variable (G : RootedGraph.{u})

theorem nn (i j : G.V) : 0 ≤ G.adj i j := G.nat.nonneg i j

theorem flip (i j : G.V) : G.adj i j = G.adj j i := G.symm.apply j i

theorem weight (i j : G.V) (pos : 0 < G.adj i j) : 1 ≤ G.adj i j := by
  obtain ⟨n,hn⟩ := G.nat i j
  have hp : 0 < n := Nat.cast_pos.mp (pos.trans_eq hn)
  rw [hn]
  exact_mod_cast (show 1 ≤ n from hp)

/-- Positivity propagates from any nonzero entry. -/
theorem positive {v : G.V → ℝ} (nonneg : ∀ i, 0 ≤ v i) (nz : v ≠ 0)
    (le : ∀ i, v i = 0 → (G.adj *ᵥ v) i ≤ 0) :
    ∀ i, 0 < v i := by
  have prop (i j) (edge : 0 < G.adj i j) (hi : v i = 0) : v j = 0 := by
    have e := le i hi
    by_contra bad
    exact e.not_gt (sum_pos' (fun k _ => mul_nonneg (G.nn i k) (nonneg k))
      ⟨j,mem_univ _,mul_pos edge (lt_of_le_of_ne (nonneg j) (Ne.symm bad))⟩)
  apply G.connected
  · apply lt_of_le_of_ne (nonneg _)
    intro h
    exact nz (funext (G.connected (fun i => v i = 0) h.symm fun i j z edge => prop i j edge z))
  · intro i j hi edge
    exact lt_of_le_of_ne (nonneg _) fun e => hi.ne' (prop j i (by rwa [G.flip]) e.symm)

/-- Perron data, normalized to total mass one. -/
structure Perron where
  r : ℝ
  v : G.V → ℝ
  nonneg : 0 ≤ r
  pos : ∀ i, 0 < v i
  total : ∑ i, v i = 1
  eigen : G.adj *ᵥ v = r • v
  dominates : ∀ (μ : ℂ) (w : G.V → ℂ), w ≠ 0 →
    G.adj.map Complex.ofReal *ᵥ w = μ • w → ‖μ‖ ≤ r

def perron : G.Perron := Classical.choice (show Nonempty G.Perron by
  let : Nonempty G.V := ⟨G.tip⟩
  obtain ⟨r,v,hr,hv,one,ev,dom⟩ := exists_nonnegative_dominant_eigenvector G.adj G.nn
  have nz : v ≠ 0 := by intro h; simp [h] at one
  exact ⟨⟨r,v,hr,G.positive hv nz (fun i h => by simp [ev,h]),one,ev,dom⟩⟩)

theorem perron_ne : G.perron.v ≠ 0 :=
  fun h => (G.perron.pos G.tip).ne' (congrFun h _)

def extended : Matrix (Option G.V) (Option G.V) ℝ := Matrix.of fun i j =>
  match i,j with
  | none,none => 0
  | some a,none | none,some a => if a = G.tip then 1 else 0
  | some a,some b => G.adj a b

/-- Attach one new edge at the root, moving the root to its new endpoint. -/
def grow : RootedGraph.{u} where
  V := Option G.V
  tip := none
  adj := G.extended
  nat := by
    rintro (_|i) (_|j)
    · exact ⟨0,by simp [extended]⟩
    · exact ⟨if j = G.tip then 1 else 0,by simp [extended]⟩
    · exact ⟨if i = G.tip then 1 else 0,by simp [extended]⟩
    · exact G.nat _ _
  symm := by
    ext (_|i) (_|j) <;> try rfl
    exact G.flip j i
  diag := by rintro (_|i); exact rfl; exact G.diag i
  connected := by
    intro P h step
    rintro (_|i)
    · exact h
    exact G.connected (fun j => P (some j)) (step _ _ h (by simp [extended]))
      (fun a b p e => step _ _ p e) i

theorem grow_head (x : Option G.V → ℝ) : (G.extended *ᵥ x) none = x (some G.tip) := by
  simp [mulVec,dotProduct,Fintype.sum_option,extended]

theorem grow_old (x : Option G.V → ℝ) (i : G.V) :
    (G.extended *ᵥ x) (some i) = (if i = G.tip then x none else 0) +
      (G.adj *ᵥ (fun j => x (some j))) i := by
  simp [mulVec,dotProduct,Fintype.sum_option,extended,ite_mul]

/-- Adding a vertex strictly increases the Perron root. -/
theorem strict : G.perron.r < G.grow.perron.r := by
  let x := G.perron.v
  let y : Option G.V → ℝ := G.grow.perron.v
  let z (i : G.V) := y (some i)
  have e (i : G.V) : (G.adj *ᵥ z) i =
      G.grow.perron.r * z i - (if i = G.tip then y none else 0) :=
    eq_sub_of_add_eq' ((G.grow_old y i).symm.trans (congrFun G.grow.perron.eigen (some i)))
  have q := symm_pair G.symm x z
  rw [show G.adj *ᵥ x = G.perron.r • x from G.perron.eigen,dotProduct_smul,
    dotProduct_comm z x,smul_eq_mul] at q
  have diff : x ⬝ᵥ (G.adj *ᵥ z) = G.grow.perron.r * (x ⬝ᵥ z) - x G.tip * y none := by
    simp only [dotProduct,e,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,
      ite_true,mul_sum]
    exact congrArg (· - x G.tip * y none) (sum_congr rfl fun i _ => by ring)
  have p : 0 < x G.tip * y none := mul_pos (G.perron.pos _) (G.grow.perron.pos none)
  have nn : 0 ≤ x ⬝ᵥ z := sum_nonneg (fun i _ =>
    mul_nonneg (G.perron.pos i).le (G.grow.perron.pos (some i)).le)
  by_contra! le
  linarith [mul_le_mul_of_nonneg_right le nn]

def tail (n : ℕ) := grow^[n] G

theorem tail_succ (n : ℕ) : G.tail (n+1) = (G.tail n).grow := Function.iterate_succ_apply' ..

theorem strictMono : StrictMono (fun n => (G.tail n).perron.r) :=
  strictMono_nat_of_lt_succ fun n => by rw [G.tail_succ]; exact (G.tail n).strict

end RootedGraph

end CatLib

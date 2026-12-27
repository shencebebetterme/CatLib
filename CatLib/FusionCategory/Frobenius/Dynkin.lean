/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:33:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallGraph
public import CatLib.LinearAlgebra.RootedGraph.Leaf

/-! # The ADE alternative below spectral radius two

At a vertex of maximal Perron weight, every outgoing edge starts a chain
ending in a leaf. On an arm of length n, the first weight is strictly
greater than n/(n+1) times the central weight. The strict inequalities
allow only the paths, the forks with two short arms, and three exceptional
forks. The root used to present the graph need not be the branching vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix Frobenius.SmallGraph
open scoped Classical
set_option maxHeartbeats 600000

universe u
variable (G : RootedGraph.{u})

/-- All neighbors, including those on the inward side of an arm. -/
def neighbors (x : G.V) : Finset G.V := univ.filter fun y => 0 < G.adj x y

@[simp] theorem mem_neighbors (x y : G.V) : y ∈ G.neighbors x ↔ 0 < G.adj x y := by
  simp [neighbors]

/-- Starting with the edge from p to x, there are n+1 edges out to the
leaf. All intermediate vertices have exactly the two indicated neighbors. -/
inductive Arm : G.V → G.V → ℕ → Prop
  | leaf {p x : G.V} (h : G.Leaf x p) : Arm p x 0
  | step {p x y : G.V} {n : ℕ} (edge : G.adj x p = 1)
      (ne : p ≠ y) (all : G.neighbors x = {p,y}) (tail : Arm x y n) : Arm p x (n+1)

/-- Shapes of connected ADE diagrams, indexed by Coxeter number. A path
may be displayed at a terminal vertex or at any interior vertex. -/
inductive IsADEAt (p : G.V) : ℕ → Prop
  | single (empty : G.neighbors p = ∅) : IsADEAt p 2
  | endpoint {x : G.V} {n : ℕ} (all : G.neighbors p = {x}) (a : G.Arm p x n) :
      IsADEAt p (n+3)
  | path {x y : G.V} {n m : ℕ} (all : G.neighbors p = {x,y}) (ne : x ≠ y)
      (a : G.Arm p x n) (b : G.Arm p y m) : IsADEAt p (n+m+4)
  | fork {x y z : G.V} {n : ℕ} (all : G.neighbors p = {x,y,z})
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (a : G.Arm p x 0) (b : G.Arm p y 0) (c : G.Arm p z n) : IsADEAt p (2*(n+3))
  | exceptional {x y z : G.V} {n : ℕ} (all : G.neighbors p = {x,y,z})
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (a : G.Arm p x 0) (b : G.Arm p y 1) (c : G.Arm p z n)
      (lo : 1 ≤ n) (hi : n ≤ 3) : IsADEAt p (if n=1 then 12 else if n=2 then 18 else 30)

variable {G} (m : G.V → G.V → ℕ) (hm : ∀ i j, G.adj i j = (m i j : ℝ))
    {r : ℝ} (d : G.V → ℝ) (pos : ∀ i, 0 < d i)
    (fp : ∀ i, ∑ j, (m i j : ℝ) * d j = r * d i) (small : r < 2)

include hm pos fp small in
private theorem arm_lower (i j : G.V) (edge : 0 < G.adj j i) (le : d i ≤ d j) :
    ∃ n : ℕ, G.Arm j i n ∧ (n+1 : ℝ) * d j < (n+2 : ℝ) * d i := by
  have sym (a b) : m a b = m b a := Nat.cast_injective (R := ℝ) (by
    rw [← hm, ← hm, G.flip])
  have one (a b) (e : 0 < G.adj a b) : m a b = 1 := by
    rw [hm, Nat.cast_pos] at e
    exact le_antisymm (simple m sym d pos fp small a b) e
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) d)
  induction i using wf.induction generalizing j with
  | h i ih =>
    have e := (sym i j).trans (one _ _ edge)
    have e' : G.adj i j = 1 := by rw [hm,e,Nat.cast_one]
    have eq := fp i
    rw [← sum_erase_add _ _ (mem_univ j), e,Nat.cast_one,one_mul] at eq
    have lt := mul_lt_mul_of_pos_right small (pos i)
    by_cases all : ∀ k ∈ univ.erase j, m i k = 0
    · rw [sum_eq_zero (fun k hk => by rw [all k hk, Nat.cast_zero,zero_mul]),zero_add] at eq
      refine ⟨0,.leaf ⟨e',?_⟩,by norm_num; linarith⟩
      intro k hk
      by_contra ne
      rwa [hm, all k (mem_erase.mpr ⟨ne,mem_univ _⟩),Nat.cast_zero,lt_self_iff_false] at hk
    push Not at all
    obtain ⟨k,hk,hne⟩ := all
    obtain ⟨lt',only⟩ := arm m sym d pos fp small i j e le k hk hne
    have ek : 0 < G.adj i k := by rw [hm,Nat.cast_pos]; omega
    have all : G.neighbors i = {j,k} := by
      ext l
      rw [mem_neighbors,mem_insert,mem_singleton]
      constructor
      · intro a
        by_contra! bad
        rw [hm,only l (mem_erase.mpr ⟨bad.1,mem_univ _⟩) bad.2,Nat.cast_zero] at a
        exact lt_irrefl _ a
      rintro (rfl|rfl)
      · rw [e']; exact zero_lt_one
      · exact ek
    obtain ⟨n,tail,b⟩ := ih k lt' i ek lt'.le
    rw [sum_eq_single_of_mem k hk (fun l hl ne => by
      rw [only l hl ne,Nat.cast_zero,zero_mul]),one _ _ ek,Nat.cast_one,one_mul] at eq
    refine ⟨n+1,.step e' (mem_erase.mp hk).1.symm all tail,?_⟩
    push_cast
    nlinarith [mul_lt_mul_of_pos_left (eq.trans_lt lt) (show 0 < (n:ℝ)+2 by positivity)]


private theorem sort_three {I : Type*} (S : Finset I) (h : S.card = 3) (f : I → ℝ) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x,y,z} ∧ f x ≤ f y ∧ f y ≤ f z := by
  obtain ⟨x,hx,lx⟩ := S.exists_min_image f (card_pos.mp (by omega))
  have two : (S.erase x).card = 2 := by rw [card_erase_of_mem hx,h]
  obtain ⟨y,hy,ly⟩ := (S.erase x).exists_min_image f (card_pos.mp (by omega))
  have one : ((S.erase x).erase y).card = 1 := by rw [card_erase_of_mem hy,two]
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have mem : z ∈ (S.erase x).erase y := by simp [hz]
  obtain ⟨zy,zx⟩ := mem_erase.mp mem
  refine ⟨x,y,z,(mem_erase.mp hy).1.symm,(mem_erase.mp zx).1.symm,zy.symm,?_,
    lx y (mem_of_mem_erase hy),ly z zx⟩
  rw [← hz,insert_erase hy,insert_erase hx]

private theorem three_arms {p x y z : G.V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (all : G.neighbors p = {x,y,z}) (d : G.V → ℝ) (pos : 0 < d p)
    (le : d x ≤ d y) (le' : d y ≤ d z) (sum : d x + d y + d z < 2 * d p)
    (arm : ∀ i ∈ G.neighbors p, ∃ n : ℕ,
      G.Arm p i n ∧ (n+1 : ℝ) * d p < (n+2 : ℝ) * d i) :
    ∃ h, G.IsADEAt p h := by
  obtain ⟨a,ha,la⟩ := arm x (by simp [all])
  obtain ⟨b,hb,lb⟩ := arm y (by simp [all])
  obtain ⟨c,hc,lc⟩ := arm z (by simp [all])
  have bound {i : G.V} {n : ℕ} (l : (n+1 : ℝ) * d p < (n+2 : ℝ) * d i)
      (k : ℕ) (u : ((k:ℝ)+2) * d i ≤ ((k:ℝ)+1) * d p) : n < k := by
    by_contra! ne
    have k' : (k : ℝ) ≤ n := by exact_mod_cast ne
    have a : d i < d p := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℝ)+2 by positivity)
      linarith
    nlinarith
  obtain rfl : a = 0 := by have := bound la 1 (by norm_num; linarith); omega
  norm_num at la
  have b' := bound lb 2 (by norm_num; linarith)
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · exact ⟨_,.fork all xy xz yz ha hb hc⟩
  norm_num at lb
  have c' := bound lc 4 (by norm_num; linarith)
  by_cases cz : c = 0
  · subst c
    exact ⟨_,.fork (all.trans (by ext; simp [or_comm])) xz xy yz.symm ha hc hb⟩
  exact ⟨_,.exceptional all xy xz yz ha hb hc (by omega) (by omega)⟩

/-- An integral undirected loopless connected graph admitting a positive
eigenvector of eigenvalue less than two is one of the ADE diagrams. -/
theorem exists_ade (G : RootedGraph.{u}) {r : ℝ} (d : G.V → ℝ) (pos : ∀ i, 0 < d i)
    (ev : G.adj *ᵥ d = r • d) (small : r < 2) : ∃ p h, G.IsADEAt p h := by
  let : Nonempty G.V := ⟨G.tip⟩
  obtain ⟨p,_,max⟩ := univ.exists_max_image d univ_nonempty
  refine ⟨p,?_⟩
  choose m hm using G.nat
  have fp (i) : ∑ j, (m i j : ℝ) * d j = r * d i := by
    simp only [← hm]
    exact congrFun ev i
  have arm (i) (hi : i ∈ G.neighbors p) :=
    arm_lower m hm d pos fp small i p ((G.mem_neighbors _ _).mp hi) (max i (mem_univ _))
  have half (i) (hi : i ∈ G.neighbors p) : d p < 2 * d i := by
    obtain ⟨n,_,l⟩ := arm i hi
    nlinarith [max i (mem_univ _),Nat.cast_nonneg (α := ℝ) n]
  have sum : ∑ i ∈ G.neighbors p, d i < 2 * d p := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right small (pos p))
    rw [← fp]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (G.neighbors p))
      (fun l _ _ => mul_nonneg (Nat.cast_nonneg _) (pos l).le))
    apply sum_le_sum
    intro i hi
    rw [← hm]
    exact le_mul_of_one_le_left (pos i).le (G.weight _ _ ((G.mem_neighbors _ _).mp hi))
  have card : (G.neighbors p).card < 4 := by
    by_contra! ge
    have a := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < (G.neighbors p).card by omega)) half
    rw [sum_const,nsmul_eq_mul,← mul_sum] at a
    have b : (4:ℝ) ≤ (G.neighbors p).card := by exact_mod_cast ge
    nlinarith [pos p]
  interval_cases e : (G.neighbors p).card
  · exact ⟨_,.single (card_eq_zero.mp e)⟩
  · obtain ⟨x,hx⟩ := card_eq_one.mp e
    obtain ⟨n,a,_⟩ := arm x (by simp [hx])
    exact ⟨_,.endpoint hx a⟩
  · obtain ⟨x,y,ne,all⟩ := card_eq_two.mp e
    obtain ⟨n,a,_⟩ := arm x (by simp [all])
    obtain ⟨m,b,_⟩ := arm y (by simp [all])
    exact ⟨_,.path all ne a b⟩
  · obtain ⟨x,y,z,xy,xz,yz,all,le,le'⟩ := sort_three _ e d
    rw [all,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton,← add_assoc] at sum
    exact three_arms xy xz yz all d (pos p) le le' sum arm

theorem exists_ade_of_perron_lt_two (G : RootedGraph.{u}) (small : G.perron.r < 2) :
    ∃ p h, G.IsADEAt p h :=
  G.exists_ade _ G.perron.pos G.perron.eigen small
end CatLib.RootedGraph

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:18:38 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Leaf

/-! # The path or fork alternative -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Filter
universe u
variable {G : RootedGraph.{u}}

private theorem edge_le {v : G.V → ℝ} (pos : ∀ i, 0 < v i) {i j : G.V}
    (e : 0 < G.adj i j) : v j ≤ G.adj i j * v j :=
  le_mul_of_one_le_left (pos _).le (G.weight _ _ e)

private theorem entry_le {v : G.V → ℝ} (pos : ∀ i, 0 < v i) (i j : G.V) :
    G.adj i j * v j ≤ (G.adj *ᵥ v) i :=
  single_le_sum (fun k _ => mul_nonneg (G.nn i k) (pos k).le) (mem_univ j)

private theorem two {v : G.V → ℝ} (pos : ∀ i, 0 < v i) {i j k : G.V}
    (e : 0 < G.adj i j) (f : 0 < G.adj i k) (ne : j ≠ k) :
    v j + v k ≤ (G.adj *ᵥ v) i := by
  apply (add_le_add (edge_le pos e) (edge_le pos f)).trans
  have h := sum_le_sum_of_subset_of_nonneg (s := {j,k}) (subset_univ _)
    (fun l _ _ => mul_nonneg (G.nn i l) (pos l).le)
  simpa [ne,mulVec,dotProduct] using h

private theorem weight_one {v : G.V → ℝ} (pos : ∀ i, 0 < v i)
    (e : ∀ i, (G.adj *ᵥ v) i ≤ 2 * v i) (t : (G.adj *ᵥ v) G.tip ≤ 8/7 * v G.tip)
    {a : G.V} (ha : 0 < G.adj G.tip a) : G.adj G.tip a = 1 := by
  obtain ⟨n,hn⟩ := G.nat G.tip a
  have small : G.adj G.tip a < 2 := by
    by_contra! big
    have x := (entry_le pos G.tip a).trans t
    have y := (entry_le pos a G.tip).trans (e a)
    rw [G.flip a G.tip] at y
    linarith [mul_le_mul_of_nonneg_right big (pos a).le,
      mul_le_mul_of_nonneg_right big (pos G.tip).le,pos G.tip]
  have p : 0 < n := Nat.cast_pos.mp (ha.trans_eq hn)
  have q : n < 2 := by exact_mod_cast hn.symm.trans_lt small
  rw [hn,show n = 1 by omega,Nat.cast_one]

private theorem fork {v : G.V → ℝ} (pos : ∀ i, 0 < v i)
    (e : ∀ i, (G.adj *ᵥ v) i ≤ 2 * v i) (t : (G.adj *ᵥ v) G.tip ≤ 8/7 * v G.tip)
    {a b : G.V} (ha : 0 < G.adj G.tip a) (hb : 0 < G.adj G.tip b) (ne : a ≠ b) :
    IsAD G := by
  have half {i j : G.V} (h : 0 < G.adj i j) : v i ≤ 2 * v j :=
    (edge_le pos (show 0 < G.adj j i by rwa [G.flip])).trans
      ((entry_le pos j i).trans (e j))
  have both := (two pos ha hb ne).trans t
  have leaf {i j : G.V} (hi : 0 < G.adj G.tip i) (hj : 0 < G.adj G.tip j)
      (ij : i ≠ j) : G.Leaf i G.tip := by
    refine ⟨(G.flip _ _).trans (weight_one pos e t hi),?_⟩
    intro k hk
    by_contra bad
    have back : 0 < G.adj i G.tip := by rwa [G.flip]
    linarith [(two pos hi hj ij).trans t,(two pos hk back bad).trans (e i),half hj,half hk,pos G.tip]
  have la := leaf ha hb ne
  have lb := leaf hb ha ne.symm
  refine .fork G a b ne la lb (G.connected _ (.inl rfl) ?_)
  rintro i j (rfl|rfl|rfl) edge
  · by_cases ja : j = a
    · exact .inr (.inl ja)
    by_cases jb : j = b
    · exact .inr (.inr jb)
    have h := sum_le_sum_of_subset_of_nonneg (s := {j,a,b}) (subset_univ _)
      (fun l _ _ => mul_nonneg (G.nn G.tip l) (pos l).le)
    have h' : G.adj G.tip j * v j + (G.adj G.tip a * v a + G.adj G.tip b * v b) ≤
        (G.adj *ᵥ v) G.tip := by simpa [ja,jb,ne,mulVec,dotProduct] using h
    exfalso
    linarith [edge_le pos ha,edge_le pos hb,edge_le pos edge,half ha,half hb,half edge,pos G.tip]
  · exact .inl (la.only j edge)
  · exact .inl (lb.only j edge)

/-- The strengthened root inequality peels off single edges until either
a vertex or a terminal fork remains. -/
theorem isAD_of_test (h : G.Test (8/7)) : IsAD G := by
  induction hn : Fintype.card G.V using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases empty : ∀ a, ¬ 0 < G.adj G.tip a
    · exact .single G (G.connected (· = G.tip) rfl (by rintro i j rfl e; exact (empty j e).elim))
    simp only [not_forall,not_not] at empty
    obtain ⟨a,ha⟩ := empty
    by_cases only : ∀ k, 0 < G.adj G.tip k → k = a
    · have l : G.Leaf G.tip a := by
        obtain ⟨v,p,e,t⟩ := h
        exact ⟨weight_one p e t ha,only⟩
      have lt : Fintype.card (G.peel l).V < Fintype.card G.V :=
        Fintype.card_subtype_lt (p := fun j => j ≠ G.tip) (not_not.mpr rfl)
      exact .path G a l (ih _ (by omega) (G.peel_test l h) rfl)
    simp only [not_forall] at only
    obtain ⟨b,hb,ne⟩ := only
    obtain ⟨v,p,e,t⟩ := h
    exact fork p e t ha hb (Ne.symm ne)

variable (G)

/-- In particular, a non-A/D family becomes supercritical within six steps. -/
theorem supercritical (h : ¬ IsAD G) : 2 < (G.tail 6).perron.r :=
  lt_of_not_ge fun le => h (isAD_of_test (G.test_six le))

/-- Qualitative path-extension obstruction. Every sufficiently long extension
is an A/D diagram or has noncyclotomic squared Perron root. -/
theorem dichotomy : ∀ᶠ n in atTop, IsAD (G.tail n) ∨
    (2 < (G.tail n).perron.r ∧ ¬ IsCyclotomicInteger (G.tail n).index) := by
  by_cases h : ∃ k, 2 < (G.tail k).perron.r
  · obtain ⟨k,hk⟩ := h
    filter_upwards [eventually_ge_atTop k,G.eventually_noncyclotomic k hk] with n hn e
    exact .inr ⟨hk.trans_le (G.strictMono.monotone hn),e⟩
  · apply Eventually.of_forall
    intro n
    left
    apply isAD_of_test
    apply test_six
    exact le_of_not_gt fun gt => h ⟨6+n,by rw [tail,Function.iterate_add_apply]; exact gt⟩

end CatLib.RootedGraph

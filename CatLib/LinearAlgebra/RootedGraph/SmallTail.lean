/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:05:06 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Dynkin

/-! # The small spectral branch of rooted A and D graphs -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
theorem leaf_value {i j : G.V} (h : G.Leaf i j) (x : G.V → ℝ) :
    (G.adj *ᵥ x) i = x j := by
  simp only [mulVec,dotProduct]
  rw [sum_eq_single j,h.edge,one_mul]
  · intro k _ ne
    rw [le_antisymm (le_of_not_gt (mt (h.only k) ne)) (G.nn i k),zero_mul]
  simp

theorem test_of_ad (ad : IsAD G) : G.Test 1 := by
  induction ad with
  | single G one =>
    have z (i j : G.V) : G.adj i j = 0 := by rw [one i,one j,G.diag]
    exact ⟨fun _ => 1,by simp,by simp [mulVec,dotProduct,z],by simp [mulVec,dotProduct,z]⟩
  | fork G a b ne ha hb all =>
    let x := fun i : G.V => if i = G.tip then (2:ℝ) else 1
    have t : (G.adj *ᵥ x) G.tip = 2 := by
      have un : (univ : Finset G.V) = {G.tip,a,b} := by ext i; simp [all i]
      simp only [mulVec,dotProduct]
      rw [un,sum_insert (by simp [ha.ne,hb.ne]),sum_insert (by simpa using ne),sum_singleton,
        G.diag,G.flip G.tip a,G.flip G.tip b,ha.edge,hb.edge]
      norm_num [x,Ne.symm ha.ne,Ne.symm hb.ne]
    refine ⟨x,fun i => by unfold x; split <;> norm_num,?_,by simp [t,x]⟩
    intro i
    rcases all i with rfl|rfl|rfl
    · norm_num [t,x]
    · rw [G.leaf_value ha]; norm_num [x,Ne.symm ha.ne]
    rw [G.leaf_value hb]; norm_num [x,Ne.symm hb.ne]
  | path G a h _ ih =>
    obtain ⟨v,p,le,t⟩ := ih
    let x (i : G.V) := if e : i ≠ G.tip then v ⟨i,e⟩ else v (G.peel h).tip
    have tip : x G.tip = v (G.peel h).tip := by simp [x]
    have atA : x a = v (G.peel h).tip := dite_eq_left h.ne
    have head : (G.adj *ᵥ x) G.tip = x G.tip := by rw [G.leaf_value h,atA,tip]
    refine ⟨x,fun i => by unfold x; split <;> apply p,?_,by rw [head,one_mul]⟩
    intro i
    by_cases hi : i = G.tip
    · subst i; rw [head,tip]; linarith [p (G.peel h).tip]
    let j : (G.peel h).V := ⟨i,hi⟩
    have same : (fun k : (G.peel h).V => x k.val) = v := funext fun k => dite_eq_left k.property
    have e := G.peel_sum h x j
    rw [same,G.flip,tip] at e
    change (G.adj *ᵥ x) j.val ≤ 2 * x i
    rw [← e,show x i = v j from dite_eq_left hi]
    by_cases eq : j.val = a
    · have ej : j = (G.peel h).tip := Subtype.ext eq
      rw [ej,show G.adj G.tip (G.peel h).tip.val = 1 from h.edge]
      linarith
    rw [le_antisymm (le_of_not_gt (mt (h.only _) eq)) (G.nn _ _),zero_mul,zero_add]
    exact le j

theorem grow_test (h : G.Test 1) : G.grow.Test 1 := by
  obtain ⟨v,p,le,t⟩ := h
  let x : Option G.V → ℝ := fun i => v (i.getD G.tip)
  refine ⟨x,fun i => p _,?_,?_⟩
  · rintro (_|i)
    · rw [show (G.grow.adj *ᵥ x) none = v G.tip from G.grow_head x]
      change v G.tip ≤ 2 * v G.tip
      linarith [p G.tip]
    change (G.extended *ᵥ x) (some i) ≤ 2 * v i
    rw [grow_old]
    change (if i = G.tip then v G.tip else 0) + (G.adj *ᵥ v) i ≤ 2 * v i
    split
    · subst i; linarith
    simpa using le i
  rw [one_mul]
  exact (G.grow_head x).le

theorem test_bound (h : G.Test 1) : G.perron.r ≤ 2 := by
  obtain ⟨v,p,le,_⟩ := h
  have pos : 0 < G.perron.v ⬝ᵥ v :=
    sum_pos (fun i _ => mul_pos (G.perron.pos i) (p i)) ⟨G.tip,mem_univ _⟩
  have a : G.perron.v ⬝ᵥ (G.adj *ᵥ v) ≤ G.perron.v ⬝ᵥ ((2:ℝ) • v) :=
    dotProduct_le_dotProduct_of_nonneg_left le (fun i => (G.perron.pos i).le)
  rw [SpectralOutliers.symm_pair G.symm,G.perron.eigen,dotProduct_smul,dotProduct_smul,
    dotProduct_comm v G.perron.v,smul_eq_mul,smul_eq_mul] at a
  exact le_of_mul_le_mul_right a pos

theorem small_tail (ad : IsAD G) (n : ℕ) :
    IsAD (G.tail n) ∧ (G.tail n).perron.r ≤ 2 := by
  have h : (G.tail n).Test 1 := by
    induction n with
    | zero => exact G.test_of_ad ad
    | succ n ih => rw [tail_succ]; exact grow_test _ ih
  refine ⟨isAD_of_test ?_,test_bound _ h⟩
  obtain ⟨v,p,le,t⟩ := h
  exact ⟨v,p,le,t.trans (mul_le_mul_of_nonneg_right (by norm_num) (p _).le)⟩
end CatLib.RootedGraph

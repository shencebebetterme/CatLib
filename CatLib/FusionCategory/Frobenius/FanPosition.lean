/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:17:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleCycleTest

/-! # An exchange position in two fans of chords

The only possible edges go from the first fan at i to the second
fan at j with i < j. Rotate a simple cycle to start with the smallest
second-fan endpoint. Both of its neighbors are in the first fan.
The remaining path starts and ends in the second fan, beyond j.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.Fan
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev Label := Bool × ℕ
def U (i : ℕ) : Label := (false,i)
def W (j : ℕ) : Label := (true,j)

def Edge (n : ℕ) (x y : Label) : Prop :=
  ∃ i j, 1 < i ∧ i < j ∧ j ≤ n ∧ ((x = U i ∧ y = W j) ∨ (x = W j ∧ y = U i))

def Outer (n j : ℕ) (p : List Label) : Prop :=
  ∃ r l s t, j ≤ r ∧ r ≤ n ∧ j ≤ l ∧ l ≤ n ∧ p = W r :: s ∧ p = t ++ [W l]

variable {V : Type} [AddCommGroup V] [Module ℂ V] (F : Label → End ℂ V)
local notation "T" => (fun l : List Label => LinearMap.trace ℂ V (List.prod (List.map F l)))

theorem rotate {n : ℕ} {a : Label} {l : List Label} (h : (a::l ++ [a]).IsChain (Edge n))
    {x : Label} (hx : x ∈ a::l) :
    ∃ t, (x::t).Perm (a::l) ∧ (x::t ++ [x]).IsChain (Edge n) ∧ T (a::l) = T (x::t) := by
  obtain ⟨p,q,e⟩ := List.append_of_mem hx
  cases p with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨_,.refl _,h,rfl⟩
  | cons b p =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    change (a :: (p ++ x::q) ++ [a]).IsChain (Edge n) at h
    refine ⟨q ++ (a::p),List.perm_append_comm (l₁ := x::q) (l₂ := a::p),?_,?_⟩
    · have f : (x::q ++ [a]).IsChain (Edge n) :=
        (show ((a::p) ++ (x::q ++ [a])).IsChain (Edge n) by
          simpa only [List.append_assoc,List.cons_append] using h).right_of_append
      have g : ((a::p) ++ [x]).IsChain (Edge n) :=
        (show ((a::p) ++ [x] ++ (q ++ [a])).IsChain (Edge n) by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using h).left_of_append
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        f.append_overlap (l₃ := p ++ [x]) (by simpa using g) (by simp)
    change T ((a::p) ++ (x::q)) = T ((x::q) ++ (a::p))
    simp only [List.map_append,List.prod_append]
    exact LinearMap.trace_mul_comm _ _ _

theorem position {n : ℕ} {a : Label} {l : List Label} (lo : 3 ≤ l.length + 1)
    (nd : (a::l).Nodup) (h : (a::l ++ [a]).IsChain (Edge n)) :
    ∃ i k j p, 1 < i ∧ 1 < k ∧ i ≠ k ∧ i < j ∧ k < j ∧ j ≤ n ∧ Outer n j p ∧
      l.length = p.length + 2 ∧ T (a::l) = T (p ++ [U i,W j,U k]) := by
  have ex : ∃ j, W j ∈ a::l := by
    cases l with
    | nil => simp at lo
    | cons b l =>
      obtain ⟨i,j,_,_,_,e⟩ := (List.isChain_cons_cons.mp h).1
      exact ⟨j,by rcases e with ⟨_,rfl⟩|⟨rfl,_⟩ <;> simp⟩
  let j := Nat.find ex
  obtain ⟨t,perm,chain,eq⟩ := rotate F h (Nat.find_spec ex)
  have min {u} (hu : W u ∈ t) : j ≤ u :=
    Nat.find_min' ex (perm.mem_iff.mp (List.mem_cons_of_mem _ hu))
  have len := perm.length_eq
  have nodup := perm.nodup_iff.mpr nd
  change (W j :: t ++ [W j]).IsChain (Edge n) at chain
  obtain ⟨x,p,y,rfl⟩ : ∃ x p y, t = x :: (p ++ [y]) := by
    cases t with
    | nil => simp only [List.length_cons,List.length_nil] at len; omega
    | cons x t =>
      cases t using List.reverseRecOn with
      | nil => simp only [List.length_cons,List.length_nil] at len; omega
      | append_singleton t y => exact ⟨_,_,_,rfl⟩
  have head := (List.isChain_cons_cons.mp chain).1
  have tail : Edge n y (W j) := by
    have t : ((W j :: x :: p) ++ [y,W j]).IsChain (Edge n) := by simpa using chain
    exact (List.isChain_cons_cons.mp t.right_of_append).1
  obtain ⟨k,hk,kj,jn,rfl⟩ : ∃ k, 1 < k ∧ k < j ∧ j ≤ n ∧ x = U k := by
    obtain ⟨k,b,hk,kb,bn,e⟩ := head
    simp [U,W] at e
    exact ⟨k,hk,by omega,by omega,e.2⟩
  obtain ⟨i,hi,ij,rfl⟩ : ∃ i, 1 < i ∧ i < j ∧ y = U i := by
    obtain ⟨i,b,hi,ib,_,e⟩ := tail
    simp [U,W] at e
    exact ⟨i,hi,by omega,e.1⟩
  refine ⟨i,k,j,p,hi,hk,?_,ij,kj,jn,?_,by simp only [List.length_cons,List.length_nil,List.length_append] at len; omega,eq.trans ?_⟩
  · rintro rfl
    simp at nodup
  · have mid : (U k :: (p ++ [U i])).IsChain (Edge n) :=
      (List.isChain_cons_cons.mp chain.left_of_append).2
    have right : ∃ r s, j ≤ r ∧ r ≤ n ∧ p = W r :: s := by
      cases p with
      | nil =>
        obtain ⟨u,v,_,_,_,e⟩ := (List.isChain_cons_cons.mp mid).1
        simp [U,W] at e
      | cons b p =>
        obtain ⟨u,r,_,_,rn,e⟩ := (List.isChain_cons_cons.mp mid).1
        simp [U,W] at e
        have a : b = W r := e.2
        subst b
        exact ⟨r,p,min (by simp),rn,rfl⟩
    obtain ⟨r,s,jr,rn,t⟩ := right
    cases p using List.reverseRecOn with
    | nil => simp at t
    | append_singleton p b =>
      have e : ((U k :: p) ++ [b,U i]).IsChain (Edge n) := by simpa using mid
      obtain ⟨u,v,_,_,vn,e⟩ := (List.isChain_cons_cons.mp e.right_of_append).1
      simp [U,W] at e
      have a : b = W v := e.1
      subst b
      exact ⟨r,v,s,p,jr,rn,min (by simp),vn,t,rfl⟩
  rw [show p ++ [U i,W j,U k] = (p ++ [U i]) ++ [W j,U k] by simp]
  change T ([W j,U k] ++ (p ++ [U i])) = T ((p ++ [U i]) ++ [W j,U k])
  simp only [List.map_append,List.prod_append]
  exact LinearMap.trace_mul_comm _ _ _

end CatLib.Frobenius.RankOneUpdate.Fan

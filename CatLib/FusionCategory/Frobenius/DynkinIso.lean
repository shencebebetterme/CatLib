/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:32:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DynkinMatch

/-! # ADE isomorphism at fixed Coxeter number

Move a path presentation to a terminal vertex. In the trivalent case
the rank distinguishes the fork and the exceptional diagrams. Pairing
the vertices of corresponding arms gives the actual adjacency
permutation, independently of any initially chosen root.
-/

@[expose] public section
namespace CatLib.RootedGraph
open scoped Classical
set_option maxHeartbeats 700000
universe u v
variable {G : RootedGraph.{u}} {H : RootedGraph.{v}}

private theorem endpoint_of_path {p x y : G.V} {n m}
    (a : G.Arm p x n) (b : G.Arm p y m) (ne : x ≠ y)
    (all : G.neighbors p = {x,y}) :
    ∃ s t, G.neighbors s = {t} ∧ G.Arm s t (n+m+1) := by
  induction a generalizing y m with
  | @leaf p x l =>
    refine ⟨x,p,?_,?_⟩
    · ext j
      rw [mem_neighbors,Finset.mem_singleton]
      exact ⟨l.only _,fun e => e.symm ▸ zero_lt_one.trans_eq l.edge.symm⟩
    · rw [zero_add]
      exact .step ((G.flip _ _).trans l.edge) ne all b
  | @step p x u n e neu nbr t ih =>
    have arm : G.Arm x p (m+1) := .step ((G.flip _ _).trans e) ne all b
    rw [show n+1+m+1=n+(m+1)+1 by omega]
    exact ih arm (Ne.symm neu) (nbr.trans (by ext; simp [or_comm]))

/-- A path, a D-series fork, or an exceptional branch, with its height
and rank read from the arm lengths. -/
theorem ade_shapes {h : ℕ} (shape : ∃ p, G.IsADEAt p h) (height : 2 < h) :
    (Fintype.card G.V = h-1 ∧ ∃ x y, G.neighbors x = {y} ∧ G.Arm x y (h-3)) ∨
    (∃ n, G.HasThreeArms 0 n ∧ h=2*(n+3)) ∨
    (G.HasThreeArms 1 1 ∧ h=12) ∨ (G.HasThreeArms 1 2 ∧ h=18) ∨ (G.HasThreeArms 1 3 ∧ h=30) := by
  obtain ⟨p,a⟩ := shape
  cases a with
  | single => omega
  | endpoint all a =>
    exact .inl ⟨by rw [card_endpoint all a];omega,_,_,all,by rwa [Nat.add_sub_cancel]⟩
  | path all ne a b =>
    refine .inl ⟨by rw [card_path all ne a b];omega,?_⟩
    simpa using endpoint_of_path a b ne all
  | fork all xy xz yz a b c =>
    exact .inr (.inl ⟨_,⟨_,_,_,_,all,xy,xz,yz,a,b,c⟩,rfl⟩)
  | @exceptional x y z n all xy xz yz a b c lo hi =>
    have t : G.HasThreeArms 1 n := ⟨_,_,_,_,all,xy,xz,yz,a,b,c⟩
    right;right
    rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl
    · exact .inl ⟨t,rfl⟩
    · exact .inr (.inl ⟨t,rfl⟩)
    · exact .inr (.inr ⟨t,rfl⟩)

theorem unrootedIso_iff_card {h : ℕ} (height : 2 < h)
    (g : ∃ p, G.IsADEAt p h) (t : ∃ q, H.IsADEAt q h) :
    G.UnrootedIso H ↔ Fintype.card G.V = Fintype.card H.V := by
  refine ⟨fun ⟨e,_⟩ => Fintype.card_congr e,fun eq => ?_⟩
  rcases ade_shapes g height with ⟨r,x,y,s,a⟩|⟨n,f,r⟩|⟨f,r⟩|⟨f,r⟩|⟨f,r⟩ <;>
    rcases ade_shapes t height with ⟨u,z,w,m,b⟩|⟨l,d,u⟩|⟨d,u⟩|⟨d,u⟩|⟨d,u⟩
  all_goals first
    | exact match_endpoints s m a b
    | exact f.matching d
    | exact f.matching (by rwa [show n = l by omega])
    | (try have := f.card)
      (try have := d.card)
      omega

end CatLib.RootedGraph

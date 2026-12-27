/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:57:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Dynkin

/-! # Vertex counts of Dynkin diagrams

An arm can meet its exterior only along the edge to its parent.
Each step excludes backtracking, so it contributes a new vertex.
Connectedness then shows that these arms exhaust the graph.
-/

@[expose] public section
namespace CatLib.RootedGraph
open Finset
open scoped Classical
set_option maxHeartbeats 550000
universe u
variable {G : RootedGraph.{u}}

private theorem closed_all (S : Finset G.V) {x : G.V} (hx : x ∈ S)
    (closed : ∀ i ∈ S, ∀ j ∈ G.neighbors i, j ∈ S) : ∀ i, i ∈ S := by
  have t : G.tip ∈ S := by
    by_contra no
    apply G.connected (fun i => i ∉ S) no _ x hx
    intro i j hi e hj
    exact hi (closed j hj i ((G.mem_neighbors _ _).mpr (by rwa [G.flip])))
  exact G.connected _ t fun i j hi e => closed i hi j ((G.mem_neighbors _ _).mpr e)

private structure ArmSet (G : RootedGraph.{u}) (p x : G.V) (S : Finset G.V) : Prop where
  start : x ∈ S
  outside : p ∉ S
  exit : ∀ i ∈ S, ∀ j ∈ G.neighbors i, j ∈ S ∨ i = x ∧ j = p
  reach : ∀ P : G.V → Prop, (∃ i ∈ S, P i) →
    (∀ i ∈ S, ∀ j ∈ S, P i → j ∈ G.neighbors i → P j) → P x

private theorem ArmSet.disjoint {p x y : G.V} {S T : Finset G.V}
    (a : ArmSet G p x S) (b : ArmSet G p y T)
    (e : p ∈ G.neighbors x) (ne : x ≠ y) : Disjoint S T := by
  apply disjoint_left.mpr
  intro i hi ti
  have hx : x ∈ T := a.reach (· ∈ T) ⟨i,hi,ti⟩ fun j _ l hl tj edge =>
    (b.exit _ tj _ edge).resolve_right fun eq => a.outside (eq.2 ▸ hl)
  exact ne ((b.exit _ hx _ e).resolve_left b.outside).1

private theorem Arm.vertices {p x : G.V} {n : ℕ} (a : G.Arm p x n) :
    ∃ S, ArmSet G p x S ∧ S.card = n+1 := by
  induction a with
  | @leaf p x h =>
    refine ⟨{x},⟨mem_singleton_self x,?_,?_,?_⟩,card_singleton x⟩
    · rw [mem_singleton]
      intro e
      have edge := h.edge
      rw [e,G.diag] at edge
      exact zero_ne_one edge
    · simp; exact fun j e => .inr (h.only j e)
    · simp; exact fun _ a _ => a
  | @step p x y n e ne all tail ih =>
    obtain ⟨S,b,card⟩ := ih
    have ny : x ∉ S := b.outside
    refine ⟨insert x S,⟨mem_insert_self _ _,?_,?_,?_⟩,by rw [card_insert_of_notMem ny,card]⟩
    · rw [mem_insert]
      rintro (rfl|h)
      · rw [G.diag] at e
        exact zero_ne_one e
      · have ex : x ∈ G.neighbors p := by rw [mem_neighbors,G.flip,e]; exact zero_lt_one
        exact ne ((b.exit _ h _ ex).resolve_left ny).1
    · intro i hi j edge
      rcases mem_insert.mp hi with rfl|h
      · rw [all,mem_insert,mem_singleton] at edge
        rcases edge with rfl|rfl
        · exact .inr ⟨rfl,rfl⟩
        · exact .inl (mem_insert_of_mem b.start)
      rcases b.exit _ h _ edge with u|⟨_,rfl⟩
      · exact .inl (mem_insert_of_mem u)
      · exact .inl (mem_insert_self _ _)
    · rintro P ⟨i,hi,pi⟩ step
      rcases mem_insert.mp hi with rfl|h
      · exact pi
      have py := b.reach P ⟨i,h,pi⟩ fun i hi j hj =>
        step i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
      refine step y (mem_insert_of_mem b.start) x (mem_insert_self _ _) py ?_
      rw [mem_neighbors,G.flip,← mem_neighbors,all]
      simp

theorem card_endpoint {p x : G.V} {n : ℕ}
    (all : G.neighbors p = {x}) (a : G.Arm p x n) :
    Fintype.card G.V = n+2 := by
  obtain ⟨X,u,cu⟩ := a.vertices
  have eq : insert p X = univ := by
    apply eq_univ_of_forall
    apply closed_all _ (mem_insert_self p _)
    intro i hi j e
    rw [mem_insert] at hi ⊢
    rcases hi with rfl|ix
    · rw [all,mem_singleton] at e
      exact .inr (e.symm ▸ u.start)
    exact (u.exit _ ix _ e).elim Or.inr (fun h => .inl h.2)
  rw [← card_univ,← eq,card_insert_of_notMem u.outside,cu]

theorem card_path {p x y : G.V} {n m : ℕ}
    (all : G.neighbors p = {x,y}) (ne : x ≠ y) (a : G.Arm p x n) (b : G.Arm p y m) :
    Fintype.card G.V = n+m+3 := by
  obtain ⟨X,u,cu⟩ := a.vertices
  obtain ⟨Y,v,cv⟩ := b.vertices
  have px : p ∈ G.neighbors x := by rw [mem_neighbors,G.flip,← mem_neighbors,all];simp
  have eq : insert p (X ∪ Y) = univ := by
    apply eq_univ_of_forall
    apply closed_all _ (mem_insert_self p _)
    intro i hi j e
    simp only [mem_insert,mem_union] at hi ⊢
    rcases hi with rfl|ix|iy
    · rw [all,mem_insert,mem_singleton] at e
      rcases e with rfl|rfl <;> simp [u.start,v.start]
    · exact (u.exit _ ix _ e).elim (fun h => .inr (.inl h)) (fun h => .inl h.2)
    · exact (v.exit _ iy _ e).elim (fun h => .inr (.inr h)) (fun h => .inl h.2)
  rw [← card_univ,← eq,card_insert_of_notMem (by simp [u.outside,v.outside]),
    card_union_of_disjoint (u.disjoint v px ne),cu,cv]
  omega

theorem card_trivalent {p x y z : G.V} {a b c : ℕ}
    (all : G.neighbors p = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ax : G.Arm p x a) (ay : G.Arm p y b) (az : G.Arm p z c) :
    Fintype.card G.V = a+b+c+4 := by
  obtain ⟨X,u,cu⟩ := ax.vertices
  obtain ⟨Y,v,cv⟩ := ay.vertices
  obtain ⟨Z,w,cw⟩ := az.vertices
  have px : p ∈ G.neighbors x := by rw [mem_neighbors,G.flip,← mem_neighbors,all];simp
  have py : p ∈ G.neighbors y := by rw [mem_neighbors,G.flip,← mem_neighbors,all];simp
  have eq : insert p (X ∪ Y ∪ Z) = univ := by
    apply eq_univ_of_forall
    apply closed_all _ (mem_insert_self p _)
    intro i hi j e
    simp only [mem_insert,mem_union] at hi ⊢
    rcases hi with rfl|(ix|iy)|iz
    · rw [all] at e
      simp only [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl|rfl <;> simp [u.start,v.start,w.start]
    · exact (u.exit _ ix _ e).elim (fun h => .inr (.inl (.inl h))) (fun h => .inl h.2)
    · exact (v.exit _ iy _ e).elim (fun h => .inr (.inl (.inr h))) (fun h => .inl h.2)
    · exact (w.exit _ iz _ e).elim (fun h => .inr (.inr h)) (fun h => .inl h.2)
  rw [← card_univ,← eq,card_insert_of_notMem (by simp [u.outside,v.outside,w.outside]),
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨u.disjoint w px xz,v.disjoint w py yz⟩),
    card_union_of_disjoint (u.disjoint v px xy),cu,cv,cw]
  omega

end CatLib.RootedGraph

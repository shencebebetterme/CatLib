/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:30:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DynkinArms

/-! # Matching arms of two Dynkin graphs

Pair corresponding vertices as we walk along two arms. The resulting
list covers every edge in both directions. Connectedness makes both
projections surjective, and counting the list makes them bijective.
-/

@[expose] public section
namespace CatLib.RootedGraph
open scoped Classical
set_option maxHeartbeats 700000
universe u v
variable {G : RootedGraph.{u}} {H : RootedGraph.{v}}

/-- An isomorphism after forgetting the distinguished vertices. -/
def UnrootedIso (G : RootedGraph.{u}) (H : RootedGraph.{v}) : Prop :=
  ∃ e : G.V ≃ H.V, ∀ i j, H.adj (e i) (e j) = G.adj i j

private def Covers (G : RootedGraph.{u}) (H : RootedGraph.{v})
    (R : G.V → H.V → Prop) (i : G.V) (j : H.V) : Prop :=
  (∀ a, 0 < G.adj i a → ∃ b, R a b ∧ H.adj j b = G.adj i a) ∧
  (∀ b, 0 < H.adj j b → ∃ a, R a b ∧ H.adj j b = G.adj i a)

private theorem surj {T : Type*} (f : T → G.V) (x : T)
    (lift : ∀ t a, 0 < G.adj (f t) a → ∃ s, f s = a) : Function.Surjective f := by
  have tip : ∃ t, f t = G.tip := by
    by_contra z
    apply G.connected (fun a => ¬ ∃ t, f t = a) z _ (f x) ⟨x,rfl⟩
    rintro i j hi e ⟨t,rfl⟩
    exact hi (lift t i (by rwa [G.flip]))
  refine G.connected (fun a => ∃ t, f t = a) tip ?_
  rintro i j ⟨t,rfl⟩ e
  exact lift t j e

private theorem match_of_cover (L : List (G.V × H.V))
    (a : G.V) (b : H.V) (mem : (a,b) ∈ L)
    (len : L.length = Fintype.card G.V) (eq : Fintype.card G.V = Fintype.card H.V)
    (step : ∀ i j, (i,j) ∈ L → Covers G H (fun x y => (x,y) ∈ L) i j) :
    G.UnrootedIso H := by
  let f (i : Fin L.length) := (L.get i).1
  let g (i : Fin L.length) := (L.get i).2
  have h (i : Fin L.length) := step (f i) (g i) (L.get_mem i)
  obtain ⟨t,_⟩ := List.mem_iff_get.mp mem
  have sf : Function.Surjective f := by
    apply surj (G:=G) _ t
    intro i x e
    obtain ⟨y,m,_⟩ := (h i).1 x e
    obtain ⟨s,p⟩ := List.mem_iff_get.mp m
    exact ⟨s,congrArg Prod.fst p⟩
  have sg : Function.Surjective g := by
    apply surj (G:=H) _ t
    intro i y e
    obtain ⟨x,m,_⟩ := (h i).2 y e
    obtain ⟨s,p⟩ := List.mem_iff_get.mp m
    exact ⟨s,congrArg Prod.snd p⟩
  let F := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sf,(Fintype.card_fin _).trans len⟩)
  let E := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨sg,(Fintype.card_fin _).trans (len.trans eq)⟩)
  refine ⟨F.symm.trans E,fun i j => ?_⟩
  obtain ⟨i,rfl⟩ := F.surjective i
  obtain ⟨j,rfl⟩ := F.surjective j
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  by_cases p : 0 < G.adj (f i) (f j)
  · obtain ⟨y,m,l⟩ := (h i).1 (f j) p
    obtain ⟨s,z⟩ := List.mem_iff_get.mp m
    obtain rfl : s = j := F.injective (by have w := congrArg Prod.fst z; exact w)
    exact (congrArg (H.adj (g i)) (congrArg Prod.snd z)).trans l
  by_cases q : 0 < H.adj (g i) (g j)
  · obtain ⟨x,m,l⟩ := (h i).2 (g j) q
    obtain ⟨s,z⟩ := List.mem_iff_get.mp m
    obtain rfl : s = j := E.injective (by have w := congrArg Prod.snd z; exact w)
    exact l.trans (congrArg (G.adj (f i)) (congrArg Prod.fst z).symm)
  exact (le_antisymm (not_lt.mp q) (H.nn _ _)).trans
    (le_antisymm (not_lt.mp p) (G.nn _ _)).symm

theorem Arm.adj_one {p x : G.V} {n} (a : G.Arm p x n) : G.adj p x = 1 := by
  rw [G.flip]
  cases a with
  | leaf h => exact h.edge
  | step e => exact e

private theorem match_arm {p x : G.V} {q y : H.V} {n}
    (a : G.Arm p x n) (b : H.Arm q y n) :
    ∃ L : List (G.V × H.V), (x,y) ∈ L ∧ L.length = n+1 ∧
      ∀ R : G.V → H.V → Prop, R p q → (∀ i j, (i,j) ∈ L → R i j) →
        ∀ i j, (i,j) ∈ L → Covers G H R i j := by
  induction a generalizing q y with
  | @leaf p x l =>
    cases b with
    | leaf r =>
      refine ⟨[(x,y)],by simp,rfl,fun R ext _ i j m => ?_⟩
      obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (List.mem_singleton.mp m))
      exact ⟨fun u e => ⟨q,(l.only u e).symm ▸ ext,by rw [l.only u e,l.edge,r.edge]⟩,
        fun v e => ⟨p,(r.only v e).symm ▸ ext,by rw [r.only v e,l.edge,r.edge]⟩⟩
  | @step p x u n left _ all a ih =>
    cases b with
    | @step _ _ v _ right _ other b =>
      obtain ⟨L,m,len,h⟩ := ih b
      refine ⟨(x,y)::L,by simp,by simp [len],fun R ext onL i j ij => ?_⟩
      have sub : ∀ i j, (i,j) ∈ L → R i j := fun i j e => onL i j (List.mem_cons_of_mem _ e)
      rcases List.mem_cons.mp ij with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        constructor
        · intro k edge
          rw [← mem_neighbors,all,Finset.mem_insert,Finset.mem_singleton] at edge
          rcases edge with rfl|rfl
          · exact ⟨q,ext,right.trans left.symm⟩
          · exact ⟨v,sub _ _ m,b.adj_one.trans a.adj_one.symm⟩
        · intro k edge
          rw [← mem_neighbors,other,Finset.mem_insert,Finset.mem_singleton] at edge
          rcases edge with rfl|rfl
          · exact ⟨p,ext,right.trans left.symm⟩
          · exact ⟨u,sub _ _ m,b.adj_one.trans a.adj_one.symm⟩
      · exact h R (onL x y (by simp)) sub i j e

theorem match_endpoints {p x : G.V} {q y : H.V} {n}
    (g : G.neighbors p = {x}) (h : H.neighbors q = {y})
    (a : G.Arm p x n) (b : H.Arm q y n) : G.UnrootedIso H := by
  obtain ⟨L,m,len,t⟩ := match_arm a b
  apply match_of_cover ((p,q)::L) p q (by simp) (by simp [len,card_endpoint g a])
    ((card_endpoint g a).trans (card_endpoint h b).symm)
  intro i j ij
  rcases List.mem_cons.mp ij with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    constructor
    · intro u edge
      rw [← mem_neighbors,g,Finset.mem_singleton] at edge
      subst u
      exact ⟨y,List.mem_cons_of_mem _ m,b.adj_one.trans a.adj_one.symm⟩
    · intro v edge
      rw [← mem_neighbors,h,Finset.mem_singleton] at edge
      subst v
      exact ⟨x,List.mem_cons_of_mem _ m,b.adj_one.trans a.adj_one.symm⟩
  · exact t _ (by simp) (fun _ _ w => List.mem_cons_of_mem _ w) _ _ e

theorem HasThreeArms.matching {m n : ℕ} (g : G.HasThreeArms m n)
    (h : H.HasThreeArms m n) : G.UnrootedIso H := by
  have eq := g.card.trans h.card.symm
  have size := g.card
  obtain ⟨p,x,y,z,s,_,_,_,a,b,c⟩ := g
  obtain ⟨q,u,v,w,r,_,_,_,d,e,f⟩ := h
  obtain ⟨L,l,len,lift⟩ := match_arm a d
  obtain ⟨M,j,mlen,mid⟩ := match_arm b e
  obtain ⟨N,k,nlen,last⟩ := match_arm c f
  apply match_of_cover ((p,q)::(L++M++N)) p q (by simp) (by simp [len,mlen,nlen,size]; omega) eq
  let R (i : G.V) (t : H.V) := (i,t) ∈ (p,q)::(L++M++N)
  have pq : R p q := by simp [R]
  have lsub : ∀ i t, (i,t) ∈ L → R i t := by simp only [R,List.mem_cons,List.mem_append]; tauto
  have msub : ∀ i t, (i,t) ∈ M → R i t := by simp only [R,List.mem_cons,List.mem_append]; tauto
  have nsub : ∀ i t, (i,t) ∈ N → R i t := by simp only [R,List.mem_cons,List.mem_append]; tauto
  intro i t hit
  simp only [List.mem_cons,List.mem_append] at hit
  rcases hit with z'|(z'|z')|z'
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z'
    constructor
    · intro i edge
      rw [← mem_neighbors,s,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at edge
      rcases edge with rfl|rfl|rfl
      · exact ⟨u,lsub _ _ l,d.adj_one.trans a.adj_one.symm⟩
      · exact ⟨v,msub _ _ j,e.adj_one.trans b.adj_one.symm⟩
      · exact ⟨w,nsub _ _ k,f.adj_one.trans c.adj_one.symm⟩
    · intro t edge
      rw [← mem_neighbors,r,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at edge
      rcases edge with rfl|rfl|rfl
      · exact ⟨x,lsub _ _ l,d.adj_one.trans a.adj_one.symm⟩
      · exact ⟨y,msub _ _ j,e.adj_one.trans b.adj_one.symm⟩
      · exact ⟨z,nsub _ _ k,f.adj_one.trans c.adj_one.symm⟩
  · exact lift R pq lsub _ _ z'
  · exact mid R pq msub _ _ z'
  · exact last R pq nsub _ _ z'

end CatLib.RootedGraph

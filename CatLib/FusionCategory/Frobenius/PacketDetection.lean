/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:13:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedForms
public import CatLib.FusionCategory.Frobenius.ChamberCancellation

/-! # Detecting a cocycle on the five diagonals of a packet chart

If its restriction to an edge is exact, the finite frame group does
not obstruct exactness on the framed edge. Consequently every path
of the chamber representative along this edge has integral zero.
Transport around the pentagon gives a single primitive.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Boundary groupCohomology Polygon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {S : FourForms V r} {ρ : Representation ℂ (Ordered r n) V}
    {p : Packets n} {ω : Integral (Rep.of ρ) Flag}
    {s x y : Diagonal} {e : Edge s x y} {b : cocycles₁ (Rep.of ρ)}

theorem OnEdge.path_zero (h : OnEdge S ρ p ω e) (hb : TrivialAlong b (p.edge r e))
    (i j : Bool) (g : Ordered r 4) :
    ω.path (ends s x y i) (ends s x y j) (p.edge r e g) b = 0 := by
  obtain ⟨ss,F,grp,fin,ι,he,⟨H⟩⟩ := h
  obtain ⟨v,hv⟩ := hb
  have van : H1π _ (restrict b ι) = 0 := by
    refine finite_restriction _ (MonoidHom.fst F (Ordered r 4)) ⟨v,?_⟩
    rintro ⟨⟨k,t⟩,hk⟩
    change k = 1 at hk
    subst k
    change ρ (ι (1,t)) v - v = b (ι (1,t))
    rw [he]
    exact hv t
  have eq := H.attach b (restrict b ι) ⟨0,fun g => by
    change b (ι g) - b (ι g) = _
    rw [sub_self,map_zero,sub_self]⟩ i j (1,g)
  rw [he,H.source.exact_zero _ van] at eq
  exact eq

private theorem propagate (h : OnEdge S ρ p ω e) (hb : TrivialAlong b (p.edge r e))
    (o : Flag) (ho : ω.segment o {s,x} b = 0 ∨ ω.segment o {s,y} b = 0) :
    ω.segment o {s,x} b = 0 ∧ ω.segment o {s,y} b = 0 ∧
    ω.path o o (p.loopAt r x) b = 0 ∧ ω.path o o (p.loopAt r y) b = 0 := by
  have seg := h.path_zero hb false true 1
  rw [map_one] at seg
  change ω.segment {s,x} {s,y} b = 0 at seg
  rw [ω.potential o,sub_eq_zero] at seg
  have hx := ho.elim id (fun hy => seg.symm.trans hy)
  have hy := seg.trans hx
  have tr (i : Flag) (g) (hi : ω.segment o i b = 0) (hg : ω.path i i g b = 0) :
      ω.path o o g b = 0 := by
    simpa only [hi,hg,map_zero,add_zero,zero_add] using ω.loop_relation o i g b
  refine ⟨hx,hy,tr _ _ hx ?_,tr _ _ hy ?_⟩
  · rw [← (p.endpoints r e).1]
    exact h.path_zero hb false false _
  · rw [← (p.endpoints r e).2]
    exact h.path_zero hb true true _

theorem detect_of_edges
    (hw : ∀ {s x y} (e : Edge s x y), OnEdge S ρ p ω e)
    (b : cocycles₁ (Rep.of ρ))
    (h0 : TrivialAlong b (p.edge r side0)) (h1 : TrivialAlong b (p.edge r side1))
    (h3 : TrivialAlong b (p.edge r side3)) :
    ∃ v : V, ∀ d ∈ ({P,Q,R,S₀,T} : Finset Diagonal),
      ρ (p.loopAt r d) v - v = b (p.loopAt r d) := by
  have exch (i j : Diagonal) : ({i,j} : Flag) = {j,i} := by ext; simp [or_comm]
  let o : Flag := {S₀,P}
  have self : ω.segment o o b = 0 := by rw [ω.potential o,sub_self]
  obtain ⟨_,q,a,c⟩ := propagate (hw side0) h0 o (.inl self)
  rw [exch S₀ Q] at q
  obtain ⟨t,_,d,f⟩ := propagate (hw side3) h3 o (.inr q)
  rw [exch Q T] at t
  obtain ⟨_,_,g,_⟩ := propagate (hw side1) h1 o (.inr t)
  obtain ⟨v,hv⟩ := ω.represents o b
  refine ⟨v,fun i hi => ?_⟩
  have hz : ω.path o o (p.loopAt r i) b = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact c
    · exact g
    · exact f
    · exact d
  exact (sub_eq_zero.mp ((hv _).symm.trans hz)).symm

theorem StandardChamber.detect (ch : StandardChamber S) (hn : 5 ≤ n)
    (ss : ρ.IsSemisimpleRepresentation) (p : Packets n)
    (b : cocycles₁ (Rep.of ρ))
    (h0 : TrivialAlong b (p.edge r side0)) (h1 : TrivialAlong b (p.edge r side1))
    (h3 : TrivialAlong b (p.edge r side3)) :
    ∃ v : V, ∀ d ∈ ({P,Q,R,S₀,T} : Finset Diagonal),
      ρ (p.loopAt r d) v - v = b (p.loopAt r d) := by
  obtain ⟨w,hw⟩ := ch hn ρ ss p
  exact detect_of_edges hw b h0 h1 h3

end CatLib.Frobenius.Hodge

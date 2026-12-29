/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:23:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DynkinRank

/-! # Recovering Dynkin arms from the rank and Coxeter number

Among trivalent diagrams a fork with two short arms has height twice
the rank minus two. At each exceptional height the exceptional diagram
has strictly fewer vertices than the fork.
-/

@[expose] public section
namespace CatLib.RootedGraph
open scoped Classical
universe u
variable {G : RootedGraph.{u}}

/-- The three arms at a branch have respectively one, `b+1`, and
`c+1` edges. The zero indices agree with the leaf case of `Arm`. -/
def HasThreeArms (G : RootedGraph.{u}) (b c : ℕ) : Prop :=
  ∃ p x y z : G.V, G.neighbors p = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    G.Arm p x 0 ∧ G.Arm p y b ∧ G.Arm p z c

theorem HasThreeArms.card {b c} (h : G.HasThreeArms b c) :
    Fintype.card G.V = b+c+4 := by
  obtain ⟨_,_,_,_,all,xy,xz,yz,x,y,z⟩ := h
  simpa using card_trivalent all xy xz yz x y z

private theorem branch {h : ℕ} (shape : ∃ p, G.IsADEAt p h) (height : 2 < h)
    (small : Fintype.card G.V < h-1) :
    ∃ b c, G.HasThreeArms b c ∧
      ((b=0 ∧ h=2*(c+3)) ∨ (b=1 ∧ 1≤c ∧ c≤3 ∧ h=(if c=1 then 12 else if c=2 then 18 else 30))) := by
  obtain ⟨p,t⟩ := shape
  cases t with
  | single => omega
  | endpoint all a => have := card_endpoint all a; omega
  | path all ne a b => have := card_path all ne a b; omega
  | fork all xy xz yz x y z =>
    exact ⟨_,_,⟨_,_,_,_,all,xy,xz,yz,x,y,z⟩,.inl ⟨rfl,rfl⟩⟩
  | exceptional all xy xz yz x y z lo hi =>
    exact ⟨_,_,⟨_,_,_,_,all,xy,xz,yz,x,y,z⟩,.inr ⟨rfl,lo,hi,rfl⟩⟩

theorem fork_of_rank {n : ℕ} (shape : ∃ p, G.IsADEAt p (2*(n+3)))
    (r : Fintype.card G.V = n+4) : G.HasThreeArms 0 n := by
  obtain ⟨b,c,e,t⟩ := branch shape (by omega) (by omega)
  have := e.card
  rcases t with h|h
  · rwa [show b = 0 by omega,show c = n by omega] at e
  · split_ifs at h <;> omega

/-- The trivalent diagram has arms of lengths one, two and r−4
when its number of vertices r excludes both the path and the fork. -/
theorem exceptional_of_rank {h r : ℕ} (shape : ∃ p, G.IsADEAt p h)
    (rank : Fintype.card G.V = r) (short : 0 < r ∧ r < h-1)
    (nonfork : h ≠ 2*(r-1)) : G.HasThreeArms 1 (r-5) := by
  obtain ⟨b,c,e,t⟩ := branch shape (by omega) (by omega)
  have := e.card
  rcases t with t|t
  · omega
  · rwa [show b = 1 by omega,show c = r-5 by omega] at e

theorem e6_of_rank (shape : ∃ p, G.IsADEAt p 12) (r : Fintype.card G.V = 6) :
    G.HasThreeArms 1 1 :=
  exceptional_of_rank shape r (by decide) (by decide)

theorem e7_of_rank (shape : ∃ p, G.IsADEAt p 18) (r : Fintype.card G.V = 7) :
    G.HasThreeArms 1 2 :=
  exceptional_of_rank shape r (by decide) (by decide)

theorem e8_of_rank (shape : ∃ p, G.IsADEAt p 30) (r : Fintype.card G.V = 8) :
    G.HasThreeArms 1 3 :=
  exceptional_of_rank shape r (by decide) (by decide)

end CatLib.RootedGraph

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Network

/-! # Checking the blocks supported on a path -/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open CatLib.Connection
set_option maxHeartbeats 1200000

def Checked {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | a :: l => p a ∧ Checked p l

theorem Checked.get {α : Type} {p : α → Prop} {l : List α}
    (h : Checked p l) (x : α) (hx : x ∈ l) : p x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [Checked] at h
    rcases List.mem_cons.mp hx with rfl | m
    · exact h.1
    · exact ih h.2 m

namespace Network
variable {N : Network} {x v : Label}

def Covers (N : Network) (v : Label) (filter : Label → Prop) (l : List (Label × Label)) :=
  ∀ z k, filter z → 0 < N.d v z → 0 < N.d v k → 0 < N.d k z → (z,k) ∈ l

def CoversCap (N : Network) (v : Label) (l : List Label) :=
  ∀ k, 0 < N.d v k → 0 < N.d k v → k ∈ l

theorem all_tri {filter : Label → Prop} {l : List (Label × Label)}
    {T : N.Vertices x} {U : N.Vertices v} {r : ℕ}
    (cover : N.Covers v filter l)
    (tests : Checked (fun p => N.TestTri r x v T U p.1 p.2) l)
    (den : ℕ) (z : Label) (hz : filter z) :
    stepTri N.direct N.inverse x v (N.vertex x T den) z = N.vertex v U den z := by
  funext k a b c
  exact N.tri_checked (tests.get (z,k) (cover z k hz a.pos b.pos c.pos)) den a b c

theorem all_cap {l : List Label} {K : N.Caps x} {L : N.Caps v} {r : ℕ}
    (cover : N.CoversCap v l) (tests : Checked (N.TestCap r x v K L) l)
    (den : ℕ) :
    stepCap N.direct x v (N.cap x K den) = N.cap v L den := by
  funext k b c
  exact N.cap_checked (tests.get k (cover k b.pos c.pos)) den b c

end Network
end CatLib.MoritaClassification.Flat

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:27:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Normal

/-! # Normalization by successive contractions in a strip sweep -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
namespace Block
variable {a b x y z w : Boundary I}
variable {f g h i : Block I}
variable {l r s t : List I} {m n : ℕ}
variable {p q : List I}

theorem Row.append (H : Row f m) (G : Piece g) (t : f.tgt = l ++ g.src ++ r) :
    Occupied (f ≫ᵇ strip l g r) := by
  induction m using Nat.strong_induction_on generalizing f g l r with
  | h m ih =>
    by_cases v : g.src = []
    · obtain ⟨n,N⟩ := H.normal
      exact N.birth G v (by simpa [v] using t)
    rcases H.cut t with ⟨a,b,i,j,A,B,rfl,rfl,rfl⟩ | ⟨a,d,p,q,j,A,jm,D,u,e,rfl,O⟩
    · exact fill A B G v
    · have ea : a.tgt = (strip p d q).src := by rw [src_strip,e]
      rw [tgt_stack ea] at t
      obtain ⟨x,y,h,K,E⟩ := O.merge D G u v
      rw [stack_assoc ea (by rw [src_strip,t]),E]
      apply ih j jm A K
      rw [← src_strip,← E,src_stack (by rw [src_strip,t]),ea]

theorem Normal.append (H : Normal f n) (G : Piece g) (t : f.tgt = l ++ g.src ++ r) :
    Occupied (f ≫ᵇ strip l g r) := by
  induction H generalizing l r g with
  | row R _ => exact R.append G t
  | @closed f h n F d _ ih =>
    obtain ⟨m,M⟩ := ih G (d.tgt.symm.trans t)
    exact ⟨_,.closed M (d.stack (by rw [src_strip,t])) (by omega)⟩
  | @sink f h n p q F D v e ih =>
    have w : (strip p h q).tgt = f.src := by simp [e,v]
    rw [tgt_stack w] at t
    obtain ⟨m,M⟩ := ih G t
    rw [stack_assoc w (by rw [src_strip,t])]
    exact ⟨_,.sink M D v (by rw [src_stack (by rw [src_strip,t]),e])⟩
  | @source f h n p q F D u v e ih =>
    have w : f.tgt = (strip p h q).src := by simp [e,u]
    have z : (strip p h q).tgt = (strip l g r).src := by rw [src_strip,← t,tgt_stack w]
    by_cases j : g.src = []
    · exact (Normal.source F D u v e).birth G j (by simpa [j] using t)
    rw [stack_assoc w z]
    rw [tgt_stack w,tgt_strip] at t
    rcases intervals t with ⟨a,rfl,rfl⟩ | ⟨a,rfl,rfl⟩ | O
    · rw [slide_right,← stack_assoc (by simp [e,u]) (by simp)]
      obtain ⟨m,M⟩ := ih (l := p ++ h.src ++ a) (r := r) G (by simp [e,u])
      exact ⟨_,.source M D u v
        (by rw [tgt_stack (by simp [e,u])]; simp [u])⟩
    · rw [← slide_right,← stack_assoc (by simp [e,u]) (by simp)]
      obtain ⟨m,M⟩ := ih (l := l) (r := a ++ h.src ++ q) G (by simp [e,u])
      exact ⟨_,.source M D u v
        (by rw [tgt_stack (by simp [e,u])]; simp [u])⟩
    · obtain ⟨x,y,b,B,E⟩ := O.merge D G v j
      rw [E]
      exact ih B (by rw [← src_strip,← E,src_stack z,w])

theorem normal (f : Block I) : ∃ n, Normal f n := by
  refine sweep (P := fun d => ∃ n, Normal d n) (fun l => (Row.id l).normal) ?_ f
  rintro x y d l r t ⟨n,h⟩
  obtain ⟨_,M⟩ := h.append (Piece.box x y) t
  exact ⟨_,M⟩

end Block
end CatLib.StringDiagram

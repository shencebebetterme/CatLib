/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:21:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Forest

/-! # The four positive overlaps of McCurdy and Street -/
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

theorem positive {s : List I} (p : s ≠ []) : ∃ a : Boundary I, a.word = s ∧ a.Positive := by
  induction s with
  | nil => contradiction
  | cons i s ih =>
    by_cases t : s = []
    · exact ⟨.wire i,by rw [t]; rfl,.wire _⟩
    obtain ⟨x,rfl,h⟩ := ih t
    exact ⟨.wire i ⋆ᵇ x,rfl,.pair (.wire _) h⟩

theorem Piece.after (H : Piece f) (K : Piece g) (q : g.src ≠ [])
    (p : f.tgt = l ++ g.src ++ r) : Piece (f ≫ᵇ wires l * g * wires r) := by
  obtain ⟨a,e,h⟩ := positive q
  obtain ⟨d,u,s⟩ := Piece.present H (a := flat f.src) (b := (window l r).plug a)
    (word_flat _).symm (by rw [word_window,e,p])
  obtain ⟨b,v,t⟩ := Piece.present K (b := flat g.tgt) e.symm (word_flat _).symm
  refine ⟨_,_,.after (window l r) d b,?_,.piece (.after h s t)⟩
  rw [Block.after,← u,← v,pre_window,suffix_window]

theorem Piece.before (H : Piece f) (K : Piece g) (q : f.tgt ≠ [])
    (p : g.src = l ++ f.tgt ++ r) : Piece (wires l * f * wires r ≫ᵇ g) := by
  obtain ⟨a,e,h⟩ := positive q
  obtain ⟨d,u,s⟩ := Piece.present K (a := (window l r).plug a) (b := flat g.tgt)
    (by rw [word_window,e,p]) (word_flat _).symm
  obtain ⟨b,v,t⟩ := Piece.present H (a := flat f.src) (word_flat _).symm e.symm
  refine ⟨_,_,.before (window l r) b d,?_,.piece (.before h t s)⟩
  rw [Block.before,← u,← v,pre_window,suffix_window]

theorem Piece.forward (H : Piece f) (K : Piece g) (q : s ≠ [])
    (p : f.tgt = l ++ s) (j : g.src = s ++ r) :
    Piece (f * wires r ≫ᵇ wires l * g) := by
  obtain ⟨a,e,h⟩ := positive q
  obtain ⟨d,u,S⟩ := Piece.present H (a := flat f.src) (b := flat l ⋆ᵇ a)
    (word_flat _).symm (by simp [word,e,p])
  obtain ⟨b,v,T⟩ := Piece.present K (a := a ⋆ᵇ flat r) (b := flat g.tgt)
    (by simp [word,e,j]) (word_flat _).symm
  refine ⟨_,_,.forward d b,?_,.piece (.forward h S T)⟩
  rw [Block.forward,← u,← v,word_flat,word_flat]

theorem Piece.backward (H : Piece f) (K : Piece g) (q : s ≠ [])
    (p : f.tgt = s ++ r) (j : g.src = l ++ s) :
    Piece (wires l * f ≫ᵇ g * wires r) := by
  obtain ⟨a,e,h⟩ := positive q
  obtain ⟨d,u,S⟩ := Piece.present H (a := flat f.src) (b := a ⋆ᵇ flat r)
    (word_flat _).symm (by simp [word,e,p])
  obtain ⟨b,v,T⟩ := Piece.present K (a := flat l ⋆ᵇ a) (b := flat g.tgt)
    (by simp [word,e,j]) (word_flat _).symm
  refine ⟨_,_,.backward d b,?_,.piece (.backward h S T)⟩
  rw [Block.backward,← u,← v,word_flat,word_flat]

end Block
end CatLib.StringDiagram

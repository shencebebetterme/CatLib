/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:22:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Contractions

/-! # Relative positions of two nonempty intervals in a common word -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
namespace Block
variable {a b x y z w : Boundary I}

variable {p u q l v r : List I}

inductive Overlap : List I → List I → List I → List I → List I → List I → Prop
  | inner (p a v b q : List I) :
      Overlap p (a ++ v ++ b) q (p ++ a) v (b ++ q)
  | outer (l a u b r : List I) :
      Overlap (l ++ a) u (b ++ r) l (a ++ u ++ b) r
  | forward (p a s b r : List I) (h : s ≠ []) :
      Overlap p (a ++ s) (b ++ r) (p ++ a) (s ++ b) r
  | backward (l a s b q : List I) (h : s ≠ []) :
      Overlap (l ++ a) (s ++ b) q l (a ++ s) (b ++ q)

theorem Overlap.symm (h : Overlap p u q l v r) : Overlap l v r p u q := by
  cases h with
  | inner => exact .outer _ _ _ _ _
  | outer => exact .inner _ _ _ _ _
  | forward _ _ _ _ _ h => exact .backward _ _ _ _ _ h
  | backward _ _ _ _ _ h => exact .forward _ _ _ _ _ h

theorem Overlap.addLeft (h : Overlap p u q l v r) (w : List I) :
    Overlap (w ++ p) u q (w ++ l) v r := by
  cases h with
  | inner => rw [← List.append_assoc]; exact .inner _ _ _ _ _
  | outer => rw [← List.append_assoc]; exact .outer _ _ _ _ _
  | forward _ _ _ _ _ h => rw [← List.append_assoc]; exact .forward _ _ _ _ _ h
  | backward _ _ _ _ _ h => rw [← List.append_assoc]; exact .backward _ _ _ _ _ h

private theorem starts (p a : List I) (e : u ++ q = a ++ v ++ r) :
    (∃ b, a = u ++ b ∧ q = b ++ v ++ r) ∨ Overlap p u q (p ++ a) v r := by
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨b,rfl,rfl⟩ | ⟨s,rfl,t⟩
  · exact Or.inl ⟨b,rfl,List.append_assoc _ _ _ |>.symm⟩
  by_cases h : s = []
  · subst s
    exact Or.inl ⟨[],by simp,by simpa using t.symm⟩
  right
  rcases List.append_eq_append_iff.mp t.symm with ⟨b,rfl,rfl⟩ | ⟨b,rfl,rfl⟩
  · exact .forward _ _ _ _ _ h
  · rw [← List.append_assoc]
    exact .inner _ _ _ _ _

theorem intervals (e : p ++ u ++ q = l ++ v ++ r) :
    (∃ z, l = p ++ u ++ z ∧ q = z ++ v ++ r) ∨
    (∃ z, p = l ++ v ++ z ∧ r = z ++ u ++ q) ∨ Overlap p u q l v r := by
  rw [List.append_assoc,List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨a,rfl,t⟩ | ⟨a,rfl,t⟩
  · rcases starts p a (by simpa using t : u ++ q = a ++ v ++ r) with ⟨b,rfl,k⟩ | h
    · exact Or.inl ⟨b,(List.append_assoc _ _ _).symm,k⟩
    · exact Or.inr (Or.inr h)
  · right
    rcases starts l a (by simpa using t : v ++ r = a ++ u ++ q) with ⟨b,rfl,k⟩ | h
    · exact Or.inl ⟨b,(List.append_assoc _ _ _).symm,k⟩
    · exact Or.inr h.symm

end Block
end CatLib.StringDiagram

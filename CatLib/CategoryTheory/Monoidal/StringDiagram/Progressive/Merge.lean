/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:23:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Intervals

/-! # Merging adjacent strips along a nonempty seam -/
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

def strip (l : List I) (f : Block I) (r : List I) := wires l * f * wires r

@[simp] theorem src_strip : (strip l f r).src = l ++ f.src ++ r := by simp [strip]
@[simp] theorem tgt_strip : (strip l f r).tgt = l ++ f.tgt ++ r := by simp [strip]

theorem strip_strip : strip p (strip l f r) q = strip (p ++ l) f (r ++ q) := by
  simp only [strip,wires_append,mul_assoc]

theorem strip_stack (e : f.tgt = g.src) :
    strip p f q ≫ᵇ strip p g q = strip p (f ≫ᵇ g) q := by
  unfold strip
  rw [interchange (by simp [e]) (by simp),interchange (by simp) e,
    stack_wires (tgt_wires _),stack_wires (tgt_wires _)]

theorem Overlap.merge (O : Overlap p f.tgt q l g.src r)
    (F : Piece f) (G : Piece g) (u : f.tgt ≠ []) (v : g.src ≠ []) :
    ∃ (a b : List I) (h : Block I), Piece h ∧
      (strip p f q ≫ᵇ strip l g r) = strip a h b := by
  generalize k : f.tgt = x at O
  generalize j : g.src = y at O
  cases O with
  | inner p a y b q =>
    subst y
    refine ⟨p,q,_,F.after G v k,?_⟩
    change _ = strip p (f ≫ᵇ strip a g b) q
    rw [← strip_stack (by rw [src_strip,k]),strip_strip]
  | outer l a x b r =>
    subst x
    refine ⟨l,r,_,F.before G u j,?_⟩
    change _ = strip l (strip a f b ≫ᵇ g) r
    rw [← strip_stack (by rw [tgt_strip,j]),strip_strip]
  | forward p a s b r h =>
    refine ⟨p,r,_,F.forward G h k j,?_⟩
    rw [← strip_stack (by simp [j,k])]
    simp only [strip,wires_append,mul_assoc]
  | backward l a s b q h =>
    refine ⟨l,q,_,F.backward G h k j,?_⟩
    rw [← strip_stack (by simp [j,k])]
    simp only [strip,wires_append,mul_assoc]

theorem slide_right (p a r : List I) (f g : Block I) :
    (strip p f (a ++ g.src ++ r) ≫ᵇ strip (p ++ f.tgt ++ a) g r) =
    (strip (p ++ f.src ++ a) g r ≫ᵇ strip p f (a ++ g.tgt ++ r)) := by
  simp only [strip,wires_append]
  simp only [mul_assoc]
  rw [interchange (by simp) (by simp),interchange (by simp) (by simp),
    interchange (by simp) (by simp),interchange (by simp) (by simp),
    interchange (by simp) (by simp),interchange (by simp) (by simp),
    interchange (by simp) (by simp),interchange (by simp) (by simp)]
  simp

end Block
end CatLib.StringDiagram

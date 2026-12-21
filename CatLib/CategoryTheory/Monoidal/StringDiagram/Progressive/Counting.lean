/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:25:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Row

/-! # Counting two-colorings independently of a strip presentation -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}

open Colors
namespace Diagram

abbrev palette (I : Type u) : I → Colors := paint.obj ∘ blank

def ink (s : Diagram I a b) : a.obj (palette I) ⟶ b.obj (palette I) :=
  s.value (palette I) (s.transport blank paint (s.trivial blank))

theorem unique_paint (s : Diagram I a b) (u : s.Label blank) :
    s.transport blank paint u = s.transport blank paint (s.trivial blank) := by
  induction s with
  | box => rfl
  | identity => rfl
  | reframe _ _ _ h => exact h u
  | parallel _ _ h k | after _ _ _ h k | before _ _ _ h k | forward _ _ h k | backward _ _ h k =>
    exact Prod.ext (h u.1) (k u.2)

end Diagram

namespace Block
variable {f g h i : Block I}
variable {l r s t : List I} {m n : ℕ}
variable {p q : List I}

open Diagram

theorem same_count {d e : Raw I} (H : d.Same e) : d.term.colorings = e.term.colorings := by
  obtain ⟨p,q,h⟩ := H
  obtain ⟨E,H⟩ := h blank paint
  have t := (H (d.term.trivial blank)).2
  rw [unique_paint e.term] at t
  obtain ⟨i,hi⟩ := mass_move (palette I) p
  obtain ⟨j,hj⟩ := mass_move (palette I) q
  change d.term.ink ≫ (q.iso (palette I)).hom = (p.iso (palette I)).hom ≫ e.term.ink at t
  rw [hi,hj] at t
  have u := congrArg mass t
  rw [mass_perm_pre,mass_perm_post] at u
  exact u

def count : Block I → ℕ :=
  Quotient.lift (fun d : Raw I => d.term.colorings) fun _ _ h => same_count h

theorem count_mk (s : Diagram I a b) : count (mk s) = s.colorings := rfl

theorem Forest.count_eq (H : Forest f n) : f.count = 2^n := by
  obtain ⟨_,_,_,rfl,h⟩ := H
  exact h.count

theorem count_after (k : Frame I) (d : Diagram I a (k.plug .empty)) (e : Diagram I .empty b) :
    count (mk (Diagram.after k d e)) = count (mk d) * count (mk e) :=
  mass_after _ k d.ink e.ink

theorem count_before (k : Frame I) (d : Diagram I a .empty) (e : Diagram I (k.plug .empty) b) :
    count (mk (Diagram.before k d e)) = count (mk d) * count (mk e) :=
  mass_before _ k d.ink e.ink

theorem add_source (G : Piece g) (v : g.src = []) (t : f.tgt = l ++ r) :
    count (f ≫ᵇ strip l g r) = count f * 2 := by
  obtain ⟨d,u⟩ := present (f := f) (a := flat f.src) (b := (window l r).plug .empty)
    (word_flat _).symm (by simp [word,t])
  obtain ⟨e,w⟩ := present (f := g) (a := .empty) (b := flat g.tgt) v (word_flat _).symm
  have M := count_after (window l r) d e
  rw [Block.after,← u,← w,pre_window,suffix_window,Forest.count_eq G,pow_one] at M
  exact M

theorem add_sink (G : Piece g) (v : g.tgt = []) (t : f.src = l ++ r) :
    count (strip l g r ≫ᵇ f) = count f * 2 := by
  obtain ⟨d,u⟩ := present (f := f) (a := (window l r).plug .empty) (b := flat f.tgt)
    (by simp [word,t]) (word_flat _).symm
  obtain ⟨e,w⟩ := present (f := g) (a := flat g.src) (b := .empty) (word_flat _).symm v
  have M := count_before (window l r) e d
  rw [Block.before,← u,← w,pre_window,suffix_window,Forest.count_eq G,pow_one,mul_comm] at M
  exact M

end Block
end CatLib.StringDiagram

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:20:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Strips

/-! # Contracted components with freely chosen boundary frames -/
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

def Forest (f : Block I) (n : ℕ) : Prop :=
  ∃ (x y : Boundary I) (d : Diagram I x y), f = mk d ∧ d.Components n

abbrev Piece (f : Block I) := Forest f 1

theorem Forest.present (H : Forest f n) (p : f.src = a.word) (q : f.tgt = b.word) :
    ∃ d : Diagram I a b, f = mk d ∧ d.Components n := by
  obtain ⟨x,y,d,rfl,h⟩ := H
  exact ⟨d.reframe (.ofWord p.symm) (.ofWord q),(reframe _ _ _).symm,
    .reframe _ _ h⟩

theorem Piece.present (H : Piece f) (p : f.src = a.word) (q : f.tgt = b.word) :
    ∃ d : Diagram I a b, f = mk d ∧ d.Connected := by
  obtain ⟨d,r,e⟩ := Forest.present H p q
  exact ⟨d,r,e.single rfl⟩

theorem empty : Forest (1 : Block I) 0 :=
  ⟨.empty,.empty,.identity .empty,rfl,.empty⟩

theorem Forest.zero (H : Forest f 0) : f = 1 := by
  obtain ⟨x,y,d,rfl,h⟩ := H
  generalize e : 0 = n at h
  induction h with
  | empty => rfl
  | reframe _ _ _ ih => rw [reframe]; exact ih e
  | _ => omega

theorem Forest.mul (H : Forest f m) (K : Forest g n) : Forest (f*g) (m+n) := by
  cases m with
  | zero => rw [H.zero,one_mul,zero_add]; exact K
  | succ m =>
    cases n with
    | zero => rw [K.zero,mul_one]; exact H
    | succ n =>
      obtain ⟨x,y,d,rfl,h⟩ := H
      obtain ⟨a,b,e,rfl,k⟩ := K
      exact ⟨_,_,d.parallel e,rfl,.parallel h k⟩

theorem wires_forest (s : List I) : Forest (Block.wires s) s.length := by
  induction s with
  | nil => exact empty
  | cons i s ih =>
    rw [show i::s = [i] ++ s from rfl,wires_append,List.length_append]
    refine Forest.mul ?_ ih
    exact ⟨_,_,.identity (.wire i),(id_word (.wire i)).symm,.piece (.wire i)⟩

theorem Piece.box (x y : Boundary I) : Piece (mk (.box x y)) :=
  ⟨_,_,_,rfl,.piece (.box x y)⟩

def window (l r : List I) : Frame I := .right (.left (flat l) .hole) (flat r)

@[simp] theorem pre_window (l r : List I) : (window l r).pre = l := by
  simp [window,Frame.pre]

@[simp] theorem suffix_window (l r : List I) : (window l r).suffix = r := by
  simp [window,Frame.suffix]

@[simp] theorem word_window (l r : List I) (x : Boundary I) :
    ((window l r).plug x).word = l ++ x.word ++ r := by rw [Frame.word,pre_window,suffix_window]

theorem Forest.after (H : Forest f n) (K : Piece g) (q : g.src = [])
    (p : f.tgt = l ++ r) : Forest (f ≫ᵇ wires l * g * wires r) (n+1) := by
  cases n with
  | zero =>
    rw [H.zero,tgt_one] at p
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp p.symm
    rw [H.zero,wires_nil,one_mul,mul_one,← wires_nil,wires_stack q.symm]
    exact K
  | succ n =>
    obtain ⟨d,u,h⟩ := H.present (a := flat f.src) (b := (window l r).plug .empty)
      (word_flat _).symm (by simp [word,p])
    obtain ⟨e,v,k⟩ := Forest.present K (a := .empty) (b := flat g.tgt) q (word_flat _).symm
    refine ⟨_,_,.after (window l r) d e,?_,.after h k⟩
    rw [Block.after,← u,← v,pre_window,suffix_window]

theorem Forest.before (H : Forest f n) (K : Piece g) (q : g.tgt = [])
    (p : f.src = l ++ r) : Forest (wires l * g * wires r ≫ᵇ f) (n+1) := by
  cases n with
  | zero =>
    rw [H.zero,src_one] at p
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp p.symm
    rw [H.zero,wires_nil,one_mul,mul_one,← wires_nil,stack_wires q]
    exact K
  | succ n =>
    obtain ⟨d,u,h⟩ := H.present (a := (window l r).plug .empty) (b := flat f.tgt)
      (by simp [word,p]) (word_flat _).symm
    obtain ⟨e,v,k⟩ := Forest.present K (a := flat g.src) (b := .empty) (word_flat _).symm q
    rw [Nat.add_comm (n+1)]
    refine ⟨_,_,.before (window l r) e d,?_,.before k h⟩
    rw [Block.before,← u,← v,pre_window,suffix_window]

end Block
end CatLib.StringDiagram

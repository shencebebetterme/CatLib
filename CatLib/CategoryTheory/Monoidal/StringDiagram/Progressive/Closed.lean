/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:26:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Counting

/-! # A closed component doubles the two-color matrix in any face -/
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

open Diagram Colors

/-- A test-matrix comparison only. A scalar cannot in general be slid
through an arbitrary wire in a monoidal category. -/
def Doubles (f g : Block I) : Prop :=
  ∃ (a b : Boundary I) (d e : Diagram I a b), f = mk d ∧ g = mk e ∧
    ∀ i j, d.ink i j = 2 * e.ink i j

theorem Doubles.tgt (H : Doubles f g) : f.tgt = g.tgt := by
  obtain ⟨_,_,_,_,rfl,rfl,_⟩ := H
  rfl

theorem Doubles.count_eq (H : Doubles f g) : count f = count g * 2 := by
  obtain ⟨_,_,d,e,rfl,rfl,h⟩ := H
  change mass d.ink = mass e.ink * 2
  rw [mul_comm]
  simp only [mass,h,Finset.mul_sum]

theorem Doubles.stack (H : Doubles f g) (t : f.tgt = h.src) :
    Doubles (f ≫ᵇ h) (g ≫ᵇ h) := by
  obtain ⟨x,y,d,e,rfl,rfl,H⟩ := H
  obtain ⟨k,K⟩ := present (a := y) (b := flat h.tgt) t.symm (word_flat _).symm
  rw [K,stack_mk,stack_mk]
  refine ⟨_,_,_,_,rfl,rfl,fun i j => ?_⟩
  change (d.ink ≫ k.ink) i j = 2 * (e.ink ≫ k.ink) i j
  simp only [Colors.comp_apply,H,Finset.mul_sum,mul_assoc]

private theorem closed_place (d : Diagram I .empty .empty) (h : d.Connected) (k : Frame I)
    (i j : ((k.plug .empty).obj (palette I)).carrier) :
    k.place (palette I) d.ink i j =
      2 * (𝟙 ((k.plug .empty).obj (palette I))) i j := by
  induction k with
  | hole =>
    have H := (Diagram.Components.piece h).count
    change (∑ i : Unit, ∑ j : Unit, d.ink i j) = 2^1 at H
    rw [Fintype.sum_unique,Fintype.sum_unique,pow_one] at H
    change d.ink i j = 2 * (𝟙 (𝟙_ Colors)) i j
    rw [id_unit,mul_one]
    exact H
  | left w k ih =>
    let X := w.obj (palette I)
    let Y := (k.plug .empty).obj (palette I)
    change (𝟙 X ⊗ₘ k.place (palette I) d.ink) i j = 2 * (𝟙 (X ⊗ Y)) i j
    rw [← id_tensorHom_id,tensor_apply,tensor_apply,ih]; ac_rfl
  | right k w ih =>
    let Y := w.obj (palette I)
    let X := (k.plug .empty).obj (palette I)
    change (k.place (palette I) d.ink ⊗ₘ 𝟙 Y) i j = 2 * (𝟙 (X ⊗ Y)) i j
    rw [← id_tensorHom_id,tensor_apply,tensor_apply,ih,mul_assoc]

theorem doubles_closed (G : Piece g) (u : g.src = []) (v : g.tgt = [])
    (t : f.tgt = l ++ r) : Doubles (f ≫ᵇ strip l g r) f := by
  obtain ⟨d,w⟩ := present (f := f) (a := flat f.src) (b := (window l r).plug .empty)
    (word_flat _).symm (by simp [t,word])
  obtain ⟨e,E,h⟩ := Piece.present G (a := .empty) (b := .empty) u v
  refine ⟨_,_,.after (window l r) d e,d,?_,w,fun i j => ?_⟩
  · rw [Block.after,← w,← E,pre_window,suffix_window]; rfl
  change (d.ink ≫ (window l r).place (palette I) e.ink) i j = 2 * d.ink i j
  conv_rhs => rw [← comp_id d.ink]
  simp only [Colors.comp_apply,closed_place e h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

end Block
end CatLib.StringDiagram

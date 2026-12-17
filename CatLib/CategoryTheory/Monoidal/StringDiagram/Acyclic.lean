/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:03:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.IntegerTest

/-! # The acyclicity criterion for connected contractions -/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
open Boundary

theorem Boundary.Positive.single {x : Boundary I} (h : x.Positive) (t : x.width = 1) :
    ∃ i, x = Boundary.wire i := by
  cases h with
  | wire i => exact ⟨i,rfl⟩
  | pair h k =>
    have a := h.width_pos
    have b := k.width_pos
    simp only [width] at t
    omega

theorem Frame.balance (k : Frame I) (x y : Boundary I) :
    (k.plug x).width + y.width = (k.plug y).width + x.width := by
  induction k <;> simp only [plug,width] <;> omega

namespace Diagram
variable {a b : Boundary I} {s : Diagram I a b}

theorem excess_after (k : Frame I) {x : Boundary I} (f : Diagram I x (k.plug a))
    (g : Diagram I a b) :
    (after k f g).excess = f.excess + g.excess + (a.width - 1 : ℤ) := by
  have := k.balance a b
  simp only [excess,weight]
  omega

theorem excess_before (k : Frame I) {x : Boundary I} (f : Diagram I a b)
    (g : Diagram I (k.plug b) x) :
    (before k f g).excess = f.excess + g.excess + (b.width - 1 : ℤ) := by
  simp only [excess,weight]
  omega

theorem excess_forward {x y z : Boundary I} (f : Diagram I a (x ⋆ᵇ y))
    (g : Diagram I (y ⋆ᵇ z) b) :
    (forward f g).excess = f.excess + g.excess + (y.width - 1 : ℤ) := by
  simp only [excess,weight,width]
  omega

theorem excess_backward {x y z : Boundary I} (f : Diagram I a (y ⋆ᵇ z))
    (g : Diagram I (x ⋆ᵇ y) b) :
    (backward f g).excess = f.excess + g.excess + (y.width - 1 : ℤ) := by
  simp only [excess,weight,width]
  omega

theorem Connected.cycles (h : s.Connected) : 0 ≤ s.excess ∧ (s.excess = 0 → s.Tree) := by
  unfold Connected at h
  induction h with
  | box => exact ⟨by simp [excess,weight],fun _ => .box _ _⟩
  | wire => exact ⟨le_rfl,fun _ => .wire _⟩
  | reframe e t _ h =>
    have eq := t.width
    simp only [excess,weight,← eq] at *
    exact ⟨h.1,fun v => .reframe e t (h.2 v)⟩
  | after m _ _ h k =>
    rw [excess_after]
    have := m.width_pos
    refine ⟨by omega,fun v => .after (m.single (by omega)) (h.2 (by omega)) (k.2 (by omega))⟩
  | before m _ _ h k =>
    rw [excess_before]
    have := m.width_pos
    refine ⟨by omega,fun v => .before (m.single (by omega)) (h.2 (by omega)) (k.2 (by omega))⟩
  | forward m _ _ h k =>
    rw [excess_forward]
    have := m.width_pos
    refine ⟨by omega,fun v => .forward (m.single (by omega)) (h.2 (by omega)) (k.2 (by omega))⟩
  | backward m _ _ h k =>
    rw [excess_backward]
    have := m.width_pos
    refine ⟨by omega,fun v => .backward (m.single (by omega)) (h.2 (by omega)) (k.2 (by omega))⟩

/-- Fixed universes for the universal tests. The preservation theorems
themselves are polymorphic in both categories and both hom universes. -/
def FrobeniusInvariant (s : Diagram I a b) : Prop :=
  ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] [MonoidalCategory C] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] [IsFrobeniusMonoidal F],
      s.Preserved c F

theorem FrobeniusInvariant.zero_excess (h : s.FrobeniusInvariant) : s.excess = 0 :=
  zero_excess_of_preserved (fun _ => ⟨⟩) s (h _ Counter.test)

/-- McCurdy–Street Theorem 3.3 for a connected contraction tree. -/
theorem Connected.frobenius_iff (h : s.Connected) :
    s.FrobeniusInvariant ↔ s.Tree :=
  ⟨fun t => h.cycles.2 t.zero_excess,fun t _ _ _ _ _ _ c F _ _ _ => t.preserved c F⟩

end Diagram
end CatLib.StringDiagram

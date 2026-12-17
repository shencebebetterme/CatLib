/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:11:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Independent
public import CatLib.CategoryTheory.Monoidal.StringDiagram.Acyclic

/-! # McCurdy–Street invariance criteria in contraction form

A presentation contracts each connected piece by nonempty overlaps.
Different pieces are placed in parallel or inserted using empty overlaps.
This includes components that begin or end in the middle of a word.
-/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
open Boundary
open Colors
namespace Diagram

/-- A forest of contracted pieces. The index counts the components.
The empty diagram is allowed by itself. In an insertion both operands
have to contribute a piece. Empty words can be added by rebracketing. -/
inductive Components : {a b : Boundary I} → Diagram I a b → ℕ → Prop
  | empty : Components (identity .empty) 0
  | piece {a b : Boundary I} {s : Diagram I a b} : s.Connected → Components s 1
  | reframe {a b x y : Boundary I} {s : Diagram I a b} {n}
      (e : Move I x a) (t : Move I b y) :
      Components s n → Components (reframe e t s) n
  | parallel {a b x y : Boundary I} {f : Diagram I a b} {g : Diagram I x y} {m n} :
      Components f (m+1) → Components g (n+1) → Components (parallel f g) (m+1+(n+1))
  | after {x b : Boundary I} {k : Frame I} {f : Diagram I x (k.plug .empty)}
      {g : Diagram I .empty b} {m n} :
      Components f (m+1) → Components g (n+1) → Components (after k f g) (m+1+(n+1))
  | before {x a : Boundary I} {k : Frame I} {f : Diagram I a .empty}
      {g : Diagram I (k.plug .empty) x} {m n} :
      Components f (m+1) → Components g (n+1) → Components (before k f g) (m+1+(n+1))
  | forward {a b x z : Boundary I} {f : Diagram I a (x ⋆ᵇ .empty)}
      {g : Diagram I (.empty ⋆ᵇ z) b} {m n} :
      Components f (m+1) → Components g (n+1) → Components (forward f g) (m+1+(n+1))
  | backward {a b x z : Boundary I} {f : Diagram I a (.empty ⋆ᵇ z)}
      {g : Diagram I (x ⋆ᵇ .empty) b} {m n} :
      Components f (m+1) → Components g (n+1) → Components (backward f g) (m+1+(n+1))

variable {a b : Boundary I} {s : Diagram I a b} {n : ℕ}

theorem Components.single (h : s.Components n) (e : n = 1) : s.Connected := by
  induction h with
  | piece t => exact t
  | reframe e' t _ ih => exact Glued.reframe e' t (ih e)
  | _ => omega

def SeparableInvariant (s : Diagram I a b) : Prop :=
  ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] [MonoidalCategory C] [MonoidalCategory D]
    (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F],
      s.Preserved c F

theorem FrobeniusInvariant.separable (h : s.FrobeniusInvariant) : s.SeparableInvariant :=
  by
    intro C D _ _ _ _ c F _ _ _
    exact h c F

def blank (_ : I) : Counter := ⟨⟩

noncomputable def colorings (s : Diagram I a b) : ℕ :=
  mass (s.value (paint.obj ∘ blank) (s.transport blank paint (s.trivial blank)))

theorem SeparableInvariant.two (h : s.SeparableInvariant) : s.colorings = 2 := by
  rw [colorings,h blank paint,mass_conjugate]

theorem Components.count (h : s.Components n) : s.colorings = 2^n := by
  induction h with
  | empty =>
    change (∑ x : Unit, ∑ y : Unit, (𝟙 (𝟙_ Colors)) x y) = _
    simp only [id_unit,Fintype.sum_unique,pow_zero]
  | piece t =>
    rw [colorings,t.preserved blank paint,mass_conjugate,pow_one]
  | reframe e t _ ih =>
    obtain ⟨i,hi⟩ := mass_move (paint.obj ∘ blank) e
    obtain ⟨j,hj⟩ := mass_move (paint.obj ∘ blank) t
    simp only [colorings,value,transport,trivial,hi,hj,mass_perm_pre,mass_perm_post]
    exact ih
  | parallel _ _ ih ik =>
    rw [pow_add,← ih,← ik]
    exact mass_tensor _ _
  | after _ _ ih ik =>
    rw [pow_add,← ih,← ik]
    exact mass_after _ _ _ _
  | before _ _ ih ik =>
    rw [pow_add,← ih,← ik]
    exact mass_before _ _ _ _
  | forward _ _ ih ik =>
    rw [pow_add,← ih,← ik]
    exact mass_forward _ _
  | backward _ _ ih ik =>
    rw [pow_add,← ih,← ik]
    exact mass_backward _ _

theorem Components.unique {m : ℕ} (h : s.Components n) (t : s.Components m) : n = m :=
  (Nat.pow_right_injective (by decide : 1 < 2)) (h.count.symm.trans t.count)

/-- Theorem 3.1. -/
theorem Components.separable_iff (h : s.Components n) : s.SeparableInvariant ↔ n = 1 := by
  constructor
  · intro t
    exact (Nat.pow_right_injective (by decide : 1 < 2))
      (h.count.symm.trans (t.two.trans (pow_one _).symm))
  · intro e _ _ _ _ _ _ c F _ _ _
    exact (h.single e).preserved c F

/-- Theorem 3.3. -/
theorem Components.frobenius_iff (h : s.Components n) :
    s.FrobeniusInvariant ↔ n = 1 ∧ s.excess = 0 := by
  constructor
  · intro t
    exact ⟨h.separable_iff.mp t.separable,t.zero_excess⟩
  · rintro ⟨a,b⟩
    have k := h.single a
    intro C D _ _ _ _ c F _ _ _
    exact (k.cycles.2 b).preserved c F

end Diagram
end CatLib.StringDiagram

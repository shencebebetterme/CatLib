/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:10:45 +08:00
-/
module

public import Mathlib.Data.Multiset.ZeroCons

/-! # Multisets of labels of maximal reduction paths -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
set_option backward.isDefEq.respectTransparency false

variable {α β : Type*} (R : α → β → α → Prop)

/-- A finite path ending at a vertex with no outgoing edge. -/
inductive Path : α → Multiset β → Prop where
  | stop {x} (terminal : ∀ a y, ¬ R x a y) : Path x 0
  | step {x y a s} (edge : R x a y) (tail : Path y s) : Path x (a ::ₘ s)

/-- Two initial edges either agree up to future choices, or can be
performed in either order, with the same labels. -/
def Diamonds : Prop :=
  ∀ ⦃x y z a b⦄, R x a y → R x b z →
    (a = b ∧ ∀ c w, R y c w ↔ R z c w) ∨ ∃ w, R y b w ∧ R z a w

variable {R} {x y : α} {a : β} {s t : Multiset β}

theorem Path.transfer (p : Path R x s) (e : ∀ c w, R x c w ↔ R y c w) : Path R y s := by
  cases p with
  | stop h => exact .stop fun c w u => h c w ((e c w).mpr u)
  | step edge tail => exact .step ((e _ _).mp edge) tail

/-- Slide any chosen first step through a terminating path. This also
gives a terminating path below the chosen step. -/
theorem Path.strip (p : Path R x s) (d : Diamonds R) (f : R x a y) :
    ∃ t, s = a ::ₘ t ∧ Path R y t := by
  induction p generalizing y a with
  | stop h => exact (h _ _ f).elim
  | @step x z b s edge tail ih =>
    rcases d edge f with ⟨rfl,e⟩ | ⟨w,g,h⟩
    · exact ⟨s,rfl,tail.transfer e⟩
    obtain ⟨u,rfl,q⟩ := ih g
    exact ⟨b ::ₘ u,Multiset.cons_swap _ _ _,.step h q⟩

theorem Path.unique (p : Path R x s) (d : Diamonds R) (q : Path R x t) : s = t := by
  induction p generalizing t with
  | stop h =>
    cases q with
    | stop => rfl
    | step edge => exact (h _ _ edge).elim
  | step edge _ ih =>
    obtain ⟨u,rfl,r⟩ := q.strip d edge
    rw [ih r]

end CatLib.FusionSeries

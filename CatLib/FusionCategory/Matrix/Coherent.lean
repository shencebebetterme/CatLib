/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:15:08 +08:00
-/
module

public import CatLib.FusionCategory.Matrix.Monoidal
public import CatLib.FusionCategory.FSymbol.Normalized
public import CatLib.FusionCategory.FSymbol.Gauge

/-! # Comparison of coherent recoupling tables

The triangle and the pentagon force all entries with a unit input, so
a comparison need only consider admissible nonunit channels.
-/

@[expose] public section
namespace FusionMat.Coherent
open FSymbol

variable {k S : Type*} [CommRing k] [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)] {e : S}
  {F G F' G' : S → S → S → S → S → S → k}

theorem eq_of_nonunit (h : Coherent N F G e) (h' : Coherent N F' G' e)
    (compare : ∀ a b c d x y, a ≠ e → b ≠ e → c ≠ e →
      N a b x → N x c d → N b c y → N a y d → F a b c d x y = F' a b c d x y) :
    F = F' := by
  have l := h.2.2.2.2.1
  have r := h.2.2.2.2.2
  funext a b c d x y
  by_cases v : N a b x ∧ N x c d ∧ N b c y ∧ N a y d
  · obtain ⟨i,j,k',p⟩ := v
    by_cases ha : a = e
    · subst a
      obtain rfl := (l _ _).mp i
      obtain rfl := (l _ _).mp p
      exact (h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 l k').trans
        (h'.2.2.2.1.left_unit h'.2.1 h'.1 h'.2.2.1 l k').symm
    by_cases hb : b = e
    · subst b
      obtain rfl := (r _ _).mp i
      obtain rfl := (l _ _).mp k'
      exact (h.2.2.2.1 _ _ _ j).trans (h'.2.2.2.1 _ _ _ j).symm
    by_cases hc : c = e
    · subst c
      obtain rfl := (r _ _).mp k'
      obtain rfl := (r _ _).mp j
      exact (h.2.2.2.1.right_unit h.2.1 h.1 h.2.2.1 r i).trans
        (h'.2.2.2.1.right_unit h'.2.1 h'.1 h'.2.2.1 r i).symm
    exact compare _ _ _ _ _ _ ha hb hc i j k' p
  · exact (h.1.eq_zero v).trans (h'.1.eq_zero v).symm

theorem rescale {K : Type*} [Field K] {A B : S → S → S → S → S → S → K}
    (h : Coherent N A B e) {g : S → S → S → Kˣ} (hg : UnitalGauge e g) :
    Coherent N (gauge g A) (gaugeInverse g B) e :=
  ⟨h.1.gauge g, h.2.1.gauge g, h.2.2.1.gauge g, h.2.2.2.1.gauge hg, h.2.2.2.2⟩

/-- To normalize an arbitrary coherent pair, it suffices to identify
the forward table in one fixed gauge. The parameter is read on the
original table, and only invariance under the chosen gauges is needed. -/
theorem normal_form_of_fixed {K I : Type*} [Field K]
    {A B : S → S → S → S → S → S → K} (h : Coherent N A B e) (valid : I → Prop)
    {read : (S → S → S → S → S → S → K) → I}
    {symbol : I → S → S → S → S → S → S → K}
    {fixed : (S → S → S → S → S → S → K) → Prop}
    (choose : ∃ g, UnitalGauge e g ∧ fixed (gauge g A))
    (invariant : ∀ g, UnitalGauge e g → read (gauge g A) = read A)
    (determine : ∀ {F G}, Coherent N F G e → fixed F →
      valid (read F) ∧ F = symbol (read F)) :
    valid (read A) ∧ ∃ g, UnitalGauge e g ∧ gauge g A = symbol (read A) := by
  obtain ⟨g,u,v⟩ := choose
  obtain ⟨root,eq⟩ := determine (h.rescale u) v
  rw [invariant g u] at root eq
  exact ⟨root,g,u,eq⟩

end FusionMat.Coherent

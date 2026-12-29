/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:03:54 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import CatLib.FusionCategory.FSymbol.Gauge
public import CatLib.FusionCategory.FSymbol.Normalized
public import CatLib.FusionCategory.Matrix.Monoidal

/-! # Channels of the representation rule of the dihedral group of order ten

The first two labels are the unit and the sign. Their two doublets
multiply to their sum, and each doublet squared contains both linear
characters and the other doublet. Throughout this construction we
impose no braiding.
-/

@[expose] public section
namespace CatLib.RepD10
open FSymbol

/-- A marked associator parameter, including the trivial root. -/
abbrev Root := {z : ℂ // z ^ 5 = 1}

theorem root_ne_zero (z : Root) : z.val ≠ 0 := by
  intro h
  have := z.property
  simp [h] at this

def N (a b c : Fin 4) : Prop :=
  if a = 0 then b = c else if b = 0 then a = c
  else if a = 1 then (if b = 1 then c = 0 else c = b)
  else if b = 1 then c = a else if a = b then c ≠ a else c.val ≥ 2

instance (a b c : Fin 4) : Decidable (N a b c) := by unfold N; infer_instance

theorem table : ∀ a b c,
    RankFour.Model.repD10.table a b c = if N a b c then 1 else 0 := by decide +kernel

theorem unit_left : ∀ a b, N 0 a b ↔ a = b := by decide
theorem unit_right : ∀ a b, N a 0 b ↔ a = b := by decide
theorem self_dual : ∀ a b, N a b 0 ↔ a = b := by decide +kernel

def swap : Equiv.Perm (Fin 4) := Equiv.swap 2 3

theorem swap_iff : ∀ a b c, N (swap a) (swap b) (swap c) ↔ N a b c := by decide +kernel

theorem relabel_iff (e : Equiv.Perm (Fin 4)) :
    (∀ a b c, N (e a) (e b) (e c) ↔ N a b c) ↔ e = Equiv.refl _ ∨ e = swap := by
  constructor
  · intro h
    have finite_test : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (∀ i j k, N (![a,b,c,d] i) (![a,b,c,d] j) (![a,b,c,d] k) ↔ N i j k) →
        a = 0 ∧ b = 1 ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)) := by decide +kernel
    have tab : ![e 0,e 1,e 2,e 3] = e := by funext i; fin_cases i <;> rfl
    obtain ⟨a,b,c⟩ := finite_test (e 0) (e 1) (e 2) (e 3) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (by rw [tab]; exact h)
    rcases c with ⟨x,y⟩|⟨x,y⟩
    · left; apply Equiv.ext; intro i; fin_cases i <;> first | exact a | exact b | exact x | exact y
    · right; apply Equiv.ext; intro i; fin_cases i <;> first | exact a | exact b | exact x | exact y
  · rintro (rfl|rfl)
    · exact fun _ _ _ => Iff.rfl
    · exact swap_iff

namespace Symbols
abbrev Table := Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ
abbrev Gauge := Fin 4 → Fin 4 → Fin 4 → ℂˣ

end Symbols
end CatLib.RepD10

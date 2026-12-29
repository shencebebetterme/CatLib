/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:00:15 +08:00
-/
module

public import CatLib.Models.RankFive.Verification
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import CatLib.FusionCategory.FSymbol.Gauge
public import CatLib.FusionCategory.FSymbol.Normalized
public import CatLib.FusionCategory.Matrix.Monoidal

/-! # The dihedral representation rule of order fourteen

The first two labels are the unit and the sign. Squaring a doublet
gives both linear characters and the next doublet in cyclic order.
Consequently every based automorphism is a rotation of the three
doublets. We do not impose a braiding on the categorification.
-/

@[expose] public section
namespace CatLib.RepD14

abbrev Label := Fin 5
abbrev Root := {z : ℂ // z ^ 7 = 1}

theorem root_ne_zero (z : Root) : z.val ≠ 0 := by
  intro h
  have := z.property
  simp [h] at this

def nextDoublet (a : Label) : Label := if a = 2 then 3 else if a = 3 then 4 else 2

def N (a b c : Label) : Prop :=
  if a = 0 then b = c else if b = 0 then a = c
  else if a = 1 then (if b = 1 then c = 0 else c = b)
  else if b = 1 then c = a
  else if a = b then c.val < 2 ∨ c = nextDoublet a
  else c.val ≥ 2 ∧ c ≠ (if b = nextDoublet a then b else a)

instance (a b c : Label) : Decidable (N a b c) := by unfold N; infer_instance

theorem table : ∀ a b c,
    RankFive.table .repD14 a b c = if N a b c then 1 else 0 := by decide +kernel

theorem unit_left : ∀ a b, N 0 a b ↔ a = b := by decide
theorem unit_right : ∀ a b, N a 0 b ↔ a = b := by decide
theorem self_dual : ∀ a b, N a b 0 ↔ a = b := by decide +kernel

def rotation : Equiv.Perm Label := (Equiv.swap 2 3).trans (Equiv.swap 2 4)

theorem rotation_iff : ∀ a b c, N (rotation a) (rotation b) (rotation c) ↔ N a b c :=
  by decide +kernel

theorem counter_iff : ∀ a b c, N (rotation.symm a) (rotation.symm b) (rotation.symm c) ↔
    N a b c := by decide +kernel

theorem relabel_iff (e : Equiv.Perm Label) :
    (∀ a b c, N (e a) (e b) (e c) ↔ N a b c) ↔
      e = Equiv.refl _ ∨ e = rotation ∨ e = rotation.symm := by
  constructor
  · intro h
    have k : ∀ a b c d f : Label, a ≠ b → a ≠ c → a ≠ d → a ≠ f →
        b ≠ c → b ≠ d → b ≠ f → c ≠ d → c ≠ f → d ≠ f →
        N a a a → N b b a → N c c b → N c c d → N d d f →
        a = 0 ∧ b = 1 ∧ ((c = 2 ∧ d = 3 ∧ f = 4) ∨
          (c = 3 ∧ d = 4 ∧ f = 2) ∨ (c = 4 ∧ d = 2 ∧ f = 3)) := by decide +kernel
    obtain ⟨a,b,m⟩ := k (e 0) (e 1) (e 2) (e 3) (e 4)
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) ((h 0 0 0).2 (by decide)) ((h 1 1 0).2 (by decide))
      ((h 2 2 1).2 (by decide)) ((h 2 2 3).2 (by decide)) ((h 3 3 4).2 (by decide))
    rcases m with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
    · left; apply Equiv.ext; intro i; fin_cases i <;> first | exact a | exact b | exact x | exact y | exact z
    · right; left; apply Equiv.ext; intro i; fin_cases i <;> first | exact a | exact b | exact x | exact y | exact z
    · right; right; apply Equiv.ext; intro i; fin_cases i <;> first | exact a | exact b | exact x | exact y | exact z
  · rintro (rfl|rfl|rfl)
    · exact fun _ _ _ => Iff.rfl
    · exact rotation_iff
    · exact counter_iff

namespace Symbols
abbrev Table := Label → Label → Label → Label → Label → Label → ℂ
abbrev Gauge := Label → Label → Label → ℂˣ
end Symbols

end CatLib.RepD14

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:35:20 +08:00
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Degree zero Tate cohomology for the trivial involution -/
@[expose] public section
noncomputable section
namespace CatLib.SwapCohomology
variable {B D : Type*} [AddCommGroup B] [AddCommGroup D]

def twice (B : Type*) [AddCommGroup B] : B →+ B := AddMonoidHom.id B + AddMonoidHom.id B

/-- Degree zero Tate cohomology for the trivial action. -/
abbrev modTwo (B : Type*) [AddCommGroup B] := B ⧸ (twice B).range

def modTwoMap (f : B →+ D) : modTwo B →+ modTwo D :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_add f x x).symm⟩)

def modTwoLift (f : B →+ D) (h : ∀ x, f (x+x) = 0) : modTwo B →+ D :=
  QuotientAddGroup.lift (twice B).range f (by rintro _ ⟨x,rfl⟩; exact h x)

theorem modTwo_eq_zero (x : B) :
    (QuotientAddGroup.mk x : modTwo B) = 0 ↔ ∃ y, y+y=x :=
  QuotientAddGroup.eq_zero_iff x

end CatLib.SwapCohomology

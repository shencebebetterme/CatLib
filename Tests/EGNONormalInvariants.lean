/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:35:46 +08:00
-/
import CatLib.RepresentationTheory.NormalInvariants

/-! The abstract group argument of EGNO 4.12.2, over a field of arbitrary characteristic. -/

open CatLib.RepresentationTheory

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (U : Subgroup G) [U.Normal]

example : (normalInvariants ρ U).toSubmodule = Representation.invariants (ρ.comp U.subtype) :=
  rfl

example [ρ.IsIrreducible] {v : V} (hv : v ≠ 0) (fixed : ∀ u : U, ρ u v = v) :
    Representation.IsTrivial (ρ.comp U.subtype) :=
  isTrivial_of_irreducible_of_normal_fixed ρ U hv fixed

example [ρ.IsSemisimpleRepresentation] (faithful : Function.Injective ρ)
    (fixed : ∀ W : Subrepresentation ρ, W ≠ ⊥ → ∃ v ∈ W, v ≠ 0 ∧ ∀ u : U, ρ u v = v) :
    U = ⊥ :=
  eq_bot_of_faithful_of_isTrivial ρ U faithful (isTrivial_of_semisimple_of_normal_fixed ρ U fixed)

example [ρ.IsSemisimpleRepresentation] (faithful : Function.Injective ρ)
    (F : ℕ → Submodule k V) (inc : Monotone F) (start : F 0 = ⊥) {n : ℕ} (stop : F n = ⊤)
    (lower : ∀ n (u : U) ⦃v : V⦄, v ∈ F (n + 1) → ρ u v - v ∈ F n) :
    U = ⊥ :=
  eq_bot_of_faithful_of_normal_flag ρ U faithful ⟨F, inc, start, ⟨n, stop⟩, lower⟩

#print axioms normalInvariants
#print axioms isTrivial_of_irreducible_of_normal_fixed
#print axioms isTrivial_of_semisimple_of_normal_fixed
#print axioms exists_nonzero_fixed_of_flag
#print axioms isTrivial_of_semisimple_of_normal_flag
#print axioms eq_bot_of_faithful_of_normal_flag

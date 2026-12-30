/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:46:36 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Root

/-! # Strict positivity under compression by a monomorphism -/

@[expose] public section
namespace CatLib.CStarCategory
open CategoryTheory Category DaggerCategory Limits

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
    {X Y : C}

/-- Compressing a positive monomorphism by a monomorphism again gives
a positive monomorphism. No finite-dimensional hypothesis is needed. -/
theorem Positive.mono_sandwich {p : X ⟶ X} (hp : Positive p) [Mono p]
    (u : Y ⟶ X) [Mono u] : Mono (u ≫ p ≫ dagger u) := by
  obtain ⟨a,ha⟩ := hp
  apply Preadditive.mono_of_cancel_zero
  intro Z f hf
  have z : (f ≫ u ≫ a) ≫ dagger (f ≫ u ≫ a) = 0 := by
    have h := congrArg (· ≫ dagger f) hf
    simp only [ha,assoc,zero_comp] at h
    simpa only [assoc,dagger_comp,dagger_dagger] using h
  have e := (comp_dagger_eq_zero_iff _).mp z
  apply (cancel_mono (u ≫ p)).mp
  rw [zero_comp,ha,← assoc u,← assoc,e,zero_comp]

end CatLib.CStarCategory

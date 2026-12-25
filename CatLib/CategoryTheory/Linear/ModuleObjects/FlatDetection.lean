/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:52:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.RelationImage
public import CatLib.CategoryTheory.Linear.ModuleObjects.Flat

/-! # Flatness is detected by centralizers of finite free algebras
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v



variable (k : Type u) [CommRing k] (A : Type*) [Ring A] [Algebra k A]

/-- One test algebra of rank n+3 for each row of n coefficients suffices. -/
theorem flat_iff_tests :
    Module.Flat k A ↔ ∀ {n : ℕ} (c : Fin n → k),
      Function.Surjective (fromCenter k (Relations.Test c) A) := by
  constructor
  · intro h n c
    exact (fromCenter_bijective k _ A).2
  · intro h
    apply Module.Flat.of_forall_isTrivialRelation
    intro n c x e
    exact Relations.trivial_of_surjective c (h c) e

/-- Flatness is equivalent to commutation of tensoring with the centralizer
of the left factor, even testing only finite free ground algebras. -/
theorem flat_iff_finite_free :
    Module.Flat k A ↔ ∀ (L : Type u) [Ring L] [Algebra k L]
      [Module.Finite k L] [Module.Free k L], Function.Surjective (fromCenter k L A) := by
  constructor
  · intro h L _ _ _ _
    exact (fromCenter_bijective k L A).2
  · intro h
    exact (flat_iff_tests k A).mpr (fun c => h (Relations.Test c))

theorem flat_iff_projective :
    Module.Flat k A ↔ ∀ (L : Type u) [Ring L] [Algebra k L]
      [Module.Finite k L] [Module.Projective k L], Function.Bijective (fromCenter k L A) := by
  constructor
  · intro h L _ _ _ _
    exact fromCenter_bijective k L A
  · intro h
    exact (flat_iff_tests k A).mpr (fun c => (h (Relations.Test c)).2)

end CatLib.ModuleObjects

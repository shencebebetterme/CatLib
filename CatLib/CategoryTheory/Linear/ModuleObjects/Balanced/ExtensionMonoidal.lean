/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:09:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.ExtensionDelta


/-! # Extension of scalars is strong monoidal
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

scoped instance extensionMonoidal : (extension k K C).Monoidal := by
  letI := extensionOplax k K C
  have : IsIso (η (extension k K C)) := by rw [eta_eq]; infer_instance
  have : ∀ X Y, IsIso (δ (extension k K C) X Y) := delta_iso k K
  exact CategoryTheory.Functor.Monoidal.ofOplaxMonoidal _

variable (k K)

theorem extension_η : η (extension k K C) = 𝟙 (𝟙_ (ModuleObjects k K C)) := eta_eq _ _

@[reassoc] theorem extension_δ (X Y : C) :
    gen k K (X ⊗ Y) ≫ hom (δ (extension k K C) X Y) =
      (gen k K X ⊗ₘ gen k K Y) ≫ q (free X) (free Y) := gen_delta k K X Y

theorem extension_ε : ε (extension k K C) = 𝟙 (𝟙_ (ModuleObjects k K C)) := by
  have h := CategoryTheory.Functor.Monoidal.ε_η (extension k K C)
  erw [extension_η, comp_id] at h
  exact h

@[reassoc] theorem extension_μ (X Y : C) :
    (gen k K X ⊗ₘ gen k K Y) ≫ q (free X) (free Y) ≫ hom (μ (extension k K C) X Y) =
    gen k K (X ⊗ Y) := by
  rw [← assoc, ← extension_δ, assoc, ← hom_comp, CategoryTheory.Functor.Monoidal.δ_μ,
    hom_id, comp_id]

/-- The adjunction is compatible with both tensor structures. -/
scoped instance monoidalAdj : (adj k K C).IsMonoidal := by
  let := (adj k K C).leftAdjointOplaxMonoidal
  exact inferInstanceAs (adj k K C).IsMonoidal

end CatLib.ModuleObjects.Balanced

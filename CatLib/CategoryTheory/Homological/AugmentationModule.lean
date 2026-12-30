/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section
/-! # Modules of algebra characters -/

noncomputable section
namespace AlgHom
universe u
variable {κ : Type u} [Field κ] {A : Type u} [Ring A] [Algebra κ A] (ε : A →ₐ[κ] κ)

/-- The rank-one module associated to a character. -/
def augmentationModule : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars ε.toRingHom).obj (ModuleCat.of κ κ)

/-- The regular module maps to the character module by evaluation. -/
def augmentationLinearMap : A →ₗ[A] ε.augmentationModule where
  toFun a := (ε a : κ)
  map_add' a b := map_add ε a b
  map_smul' a b := map_mul ε a b

end AlgHom

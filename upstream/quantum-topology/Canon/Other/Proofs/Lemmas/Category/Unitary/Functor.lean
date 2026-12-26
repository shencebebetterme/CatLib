/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

@[expose] public section
/-! # Unitary forms of braided functors -/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace MonoidalUnitaryStructure

section Tensor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  (U : MonoidalUnitaryStructure C) {X Y X' Y' : C}

theorem dagger_whiskerRight (f : X ⟶ Y) (Z : C) : U.dagger (f ▷ Z) = U.dagger f ▷ Z := by
  rw [← tensorHom_id, U.dagger_tensorHom, U.dagger_id', tensorHom_id]

theorem dagger_whiskerLeft (Z : C) (f : X ⟶ Y) : U.dagger (Z ◁ f) = Z ◁ U.dagger f := by
  rw [← id_tensorHom, U.dagger_tensorHom, U.dagger_id', id_tensorHom]

variable {U}

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  (hU : U.IsPositiveDefinite)

include hU

end Tensor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [IsFusionCategory ℂ D]
  {UC : MonoidalUnitaryStructure C} {UD : MonoidalUnitaryStructure D}
  (hC : UC.IsPositiveDefinite) (hD : UD.IsPositiveDefinite)

include hC hD

variable [BraidedCategory C] [BraidedCategory D]

variable {B : Type u₃} [Category.{v₃} B] [MonoidalCategory B]

end MonoidalUnitaryStructure

end Canon

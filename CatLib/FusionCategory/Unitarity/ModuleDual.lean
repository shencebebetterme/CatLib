/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:12:30 +08:00
-/
module

public import CatLib.FusionCategory.SemisimpleDual
public import CatLib.FusionCategory.Unitarity.ModuleFunctorCategory
public import CatLib.FusionCategory.Unitarity.ReverseTensor

/-! # The unitary fusion dual of a semisimple module category

The monoidal opposite converts diagrammatic composition into the tensor
product `(F ⊗ G)(m) = F(G(m))` of the fusion dual. Both reversal and
evaluation preserve the chosen pointwise adjoints on module transformations.
-/

@[expose] public section
noncomputable section

namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

section Dual

variable (C : Type*) {M : Type*} [Category* C] [Category* M]
  [UFC C] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
  [CStarCategory M] [DaggerAction C M] [FiniteAbelianCategory ℂ M]
  (sM : ∀ m : M, IsFiniteSemisimple m)

local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C M M)

/-- The comparison with the ordinary composition tensor on the dual
does not require indecomposability of the module category. -/
def dualEquivalence : (U)ᴹᵒᵖ ≌ DualModuleCategory C M ℂ :=
  reversedEquivalence (rightExactEquivalence C sM sM)

instance : (dualEquivalence C sM).functor.Additive :=
  inferInstanceAs (reversedEquivalence (rightExactEquivalence C sM sM)).functor.Additive

instance : (dualEquivalence C sM).functor.Linear ℂ :=
  inferInstanceAs ((reversedEquivalence (rightExactEquivalence C sM sM)).functor.Linear ℂ)

instance : (dualEquivalence C sM).functor.Monoidal :=
  inferInstanceAs (reversedEquivalence (rightExactEquivalence C sM sM)).functor.Monoidal

end Dual

universe v
variable (C : Type*) {M : Type*} [Category.{v} C] [Category.{v} M]
  [UFC C] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
  [CStarCategory M] [DaggerAction C M] [FiniteAbelianCategory ℂ M]
  (sM : ∀ m : M, IsFiniteSemisimple m)

local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C M M)

/-- All finite semisimple module categories, including decomposable
ones, have a multifusion dual on unitary endofunctors. -/
@[instance_reducible] def multifusionDual : MultifusionCategory ℂ (U)ᴹᵒᵖ := by
  let d := DualModuleCategory.multifusion (C := C) ℂ sM
  let := d.rigid
  exact MultifusionCategory.ofMonoidalEquivalence ℂ (dualEquivalence C sM)

variable [Nonempty (SimpleClass M)]
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))

/-- The unitary module endofunctors of a nonzero indecomposable finite
semisimple module category form a unitary fusion category. -/
@[instance_reducible] def unitaryDual : UFC (U)ᴹᵒᵖ := by
  let d := DualModuleCategory.fusion (C := C) ℂ sM irr
  let := d.rigid
  let := functorCStar C M sM
  exact {
    toFusionCategory := FusionCategory.ofMonoidalEquivalence ℂ (dualEquivalence C sM)
    cstar := CStarCategory.reverseTensor U
    unitaryMonoidal := UnitaryMonoidalCategory.reverseTensor U }

end CatLib.Unitary.Modules

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:21:32 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.PresentedFunctors
public import CatLib.FusionCategory.Unitarity.SemisimplePresentation
public import CatLib.FusionCategory.Unitarity.HilbertPresentation

/-! # Hilbert presentations for multifusion duals

No dagger is needed on the given finite semisimple module category.
The presentation by a product of connected Q-systems realizes the
entire dual on unitary functors, including the tensor comparison.
-/

@[expose] public section
noncomputable section

namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

universe v
variable (C : Type*) {M : Type*} [Category.{v} C] [Category* M]
  [UFC C] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
  (sM : ∀ m : M, IsFiniteSemisimple m)

/-- An explicit tensor model for the dual using a chosen unitary presentation. -/
def dualModelOfEquivalence {P : Type*} [Category.{v} P] [Abelian P] [Linear ℂ P]
    [MonoidalLeftAction C P] [LinearModuleCategory C P ℂ] [CStarCategory P] [DaggerAction C P]
    [FiniteAbelianCategory ℂ P] (S : ModuleEquivalence C P M) :
    GradedHilbert.UnitaryModel (DualModuleCategory C M ℂ) := by
  let := Abelian.hasFiniteBiproducts (C := P)
  let := Abelian.hasFiniteBiproducts (C := M)
  let e := S.toFunctor.asEquivalence
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let sP := isFiniteSemisimple_of_equivalence e sM
  let := multifusionDual C sP
  let := functorCStar C P sP
  let := CStarCategory.reverseTensor (unitaryFunctor C P P).FullSubcategory
  let := UnitaryMonoidalCategory.reverseTensor (unitaryFunctor C P P).FullSubcategory
  let U := GradedHilbert.UnitaryModel.ofUnitary
    ((unitaryFunctor C P P).FullSubcategory)ᴹᵒᵖ
  exact (U.postcompose (dualEquivalence C sP)).postcompose (S.dualEquivalence ℂ)

/-- The entire multifusion dual, with no hypothesis on its unit object. -/
def dualModelOfFinite [FiniteAbelianCategory ℂ M] :
    GradedHilbert.UnitaryModel (DualModuleCategory C M ℂ) :=
  dualModelOfEquivalence C sM (Classical.choice (Presentation.nonempty C sM)).comparison

variable [Nonempty (SimpleClass M)]
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))

/-- A fusion dual of a unitary fusion category admits a Hilbert tensor model.
There is no choice of dagger, separator or algebra presentation in the hypotheses. -/
def dualModel : GradedHilbert.UnitaryModel (DualModuleCategory C M ℂ) := by
  let P := Classical.choice (Presentation.nonempty_of_indecomposable C sM inferInstance irr)
  exact dualModelOfEquivalence C sM P.comparison

end CatLib.Unitary.Modules

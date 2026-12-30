/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:21:32 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.PresentedFunctors
public import CatLib.FusionCategory.Unitarity.HilbertPresentation

/-! # Hilbert presentations for fusion duals

A nonzero indecomposable semisimple module category need not be given
with a dagger. Its connected Q-system presentation computes the entire
fusion dual on unitary functors, including the tensor comparison.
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
variable (C : Type*) {M : Type*} [Category.{v} C] [Category.{v} M]
  [UFC C] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
  (sM : ∀ m : M, IsFiniteSemisimple m) [Nonempty (SimpleClass M)]
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))

/-- An explicit tensor model for the dual using a chosen unitary presentation. -/
def dualModelOfEquivalence {P : Type*} [Category.{v} P] [Abelian P] [Linear ℂ P]
    [MonoidalLeftAction C P] [LinearModuleCategory C P ℂ] [CStarCategory P] [DaggerAction C P]
    [FiniteAbelianCategory ℂ P] (S : ModuleEquivalence C P M) :
    GradedHilbert.UnitaryModel (DualModuleCategory C M ℂ) := by
  let := Abelian.hasFiniteBiproducts (C := P)
  let := Abelian.hasFiniteBiproducts (C := M)
  let e := S.toFunctor.asEquivalence
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : Nonempty (SimpleClass P) :=
    Nonempty.map (SimpleClass.equivOfEquivalence e).symm inferInstance
  let sP := isFiniteSemisimple_of_equivalence e sM
  let := unitaryDual C sP (S.indecomposable_of_equivalence sM irr)
  let U := GradedHilbert.UnitaryModel.ofUnitary
    ((unitaryFunctor C P P).FullSubcategory)ᴹᵒᵖ
  exact (U.postcompose (dualEquivalence C sP)).postcompose (S.dualEquivalence ℂ)

/-- A dual of a unitary fusion category admits a Hilbert tensor model.
There is no choice of dagger, separator or algebra presentation in the hypotheses. -/
def dualModel : GradedHilbert.UnitaryModel (DualModuleCategory C M ℂ) := by
  let h := (ModuleInternalHom.indecomposable_iff_dagger_presentation C M).mp
    ⟨inferInstance,sM,irr⟩
  let q := h.choose_spec.choose
  let E := h.choose_spec.choose_spec.2.choose
  let := q.moduleAbelian
  let := q.moduleCStar
  let := q.linearAction
  let := q.finiteModule
  exact dualModelOfEquivalence C sM irr E.inverse

end CatLib.Unitary.Modules

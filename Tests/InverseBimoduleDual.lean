/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:30:59 +08:00
-/
import CatLib.FusionCategory.Morita.InverseDual

/-! # Testing the original translation functor of an arbitrary inverse bimodule -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite CatLib

universe u
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D C}
    (p : InverseBimoduleCategories.{u,u+1} k C D M.carrier N.carrier)

include p in
example : IsIndecomposableSemisimpleAction (C := C) (M := M.carrier) := p.indecomposable

include p in
example {X Y : D} (a : M.bimodule.rightTranslations.obj X ⟶ M.bimodule.rightTranslations.obj Y) :
    ∃! f : X ⟶ Y, M.bimodule.rightTranslations.map f = a := by
  let ff := p.fullyFaithful_rightTranslations
  exact ⟨ff.preimage a,ff.map_preimage a,fun f h => ff.map_injective (h.trans (ff.map_preimage a).symm)⟩

variable [IsAlgClosed k] [CharZero k]

include p in
example : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := p.globalFPDim_eq

include p in
example : M.rightActionDual.IsEquivalence := p.rightActionDual_isEquivalence

example (h : M.HasInverse) (X : D) (m : M.carrier) :
    (h.moritaDual.equiv.functor.obj (mop X)).unmop.obj.toFunctor.obj m =
      (MonoidalRightAction.actionRight M.carrier X).obj m := rfl

example (h : M.HasInverse) : LinearBraidedEquivalence k (Center C) (Center D) :=
  h.centerEquivalence

#print axioms CatLib.RelativeDeligneTensorProduct.faithful_second_of_retract
#print axioms CatLib.BimoduleTensorProduct.exists_translation
#print axioms CatLib.InverseBimoduleCategories.exists_faithful_second
#print axioms CatLib.InverseBimoduleCategories.fullyFaithful_rightTranslations
#print axioms CatLib.InverseBimoduleCategories.fullyFaithful_dual
#print axioms CatLib.InverseBimoduleCategories.dualUnitScalars
#print axioms CatLib.InverseBimoduleCategories.indecomposable
#print axioms CatLib.InverseBimoduleCategories.globalFPDim_eq
#print axioms CatLib.InverseBimoduleCategories.rightActionDual_isEquivalence
#print axioms CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.moritaDual
#print axioms CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.morita
#print axioms CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.centerEquivalence

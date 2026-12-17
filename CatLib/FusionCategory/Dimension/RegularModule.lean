/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:28:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalInternalEnd
public import CatLib.FusionCategory.MoritaAlgebraPresentation

/-! # Dimension of the transported regular module

The image of the regular right module under any module equivalence has
squared normalized dimension equal to the dimension of the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C M : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)

include hd irr ss norm in
theorem regular_square (A : Mon C) (T : ModuleEquivalence C (RightModules A.X) M) :
    d (T.toFunctor.obj (RightModules.regular A.X)) ^ 2 = fusionFPDim ℂ A.X := by
  let R := RightModules.regular A.X
  let n := T.toFunctor.obj R
  obtain ⟨B,⟨q⟩⟩ := ModuleInternalHom.exists_rep (C := C) ℂ n n
  let := SimpleClass.fintype ℂ C
  let : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  let : T.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : T.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ T.toModuleFunctor
  rw [← internalEnd_fpDim hd irr ss norm q, fusionFPDim_sum_simples, fusionFPDim_sum_simples]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(actingHomLinearEquiv ℂ q i.rep).finrank_eq]
  let E := LinearEquiv.ofBijective (T.toFunctor.mapLinearMap ℂ (X := i.rep ⊙ₗ R) (Y := R))
    ⟨T.toFunctor.map_injective,T.toFunctor.map_surjective⟩
  refine congrArg (fun r : ℕ => (r : ℝ) * fusionFPDim ℂ i.rep) ?_
  exact (Linear.homCongr ℂ (Functor.LeftLinear.μₗIso T.toFunctor i.rep R)
    (Iso.refl n)).finrank_eq.trans (E.finrank_eq.symm.trans
      (LinearAdjunction.homEquiv ℂ (rightModuleMonad A.X).adj i.rep R).finrank_eq.symm)

end CatLib.Frobenius.Local

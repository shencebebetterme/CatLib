/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:41:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.MonoidalExtension
public import CatLib.TensorCategory.Condensation.AugmentedQuotient
public import CatLib.TensorCategory.Condensation.FreeTensor

/-! # Monoidal comparison of an augmented extension on free modules -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [HasCoequalizers C] [HasCoequalizers D]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (F : C ⥤ D) [F.Braided] [PreservesColimitsOfShape WalkingParallelPair F]
    (A : CommMon C) (χ : F.mapMon.obj A.toMon ⟶ Mon.trivial D)
local instance : IsCommMonObj A.toMon.X := A.comm

/-- A braided augmented extension factors the original tensor functor through
free modules by a monoidal natural isomorphism. -/
theorem augmentedFreeIso_monoidal (tr : ∀ X : C, Centralizes X A.X)
    (tr' : ∀ Y : D, Centralizes Y (F.obj A.X)) (sep : IsSeparableAlgebraObject A.X) :
    letI := braidedOfTransparent A.toMon.X tr
    letI := augmentedExtensionBraided F A tr tr' χ sep
    NatTrans.IsMonoidal (augmentedFreeIso F A.toMon χ).hom := by
  let := braidedOfTransparent A.toMon.X tr
  let := augmentedExtensionBraided F A tr tr' χ sep
  let : (augmentedMonadAction F A.toMon χ).extension.LaxMonoidal :=
    inferInstanceAs (augmentedExtension F A.toMon χ).LaxMonoidal
  have := augmentedQuotient_monoidal F A χ tr tr' sep
  let T := rightModuleMonad A.toMon.X
  have : T.adj.IsMonoidal := by
    let := T.adj.leftAdjointOplaxMonoidal
    infer_instance
  exact (augmentedMonadAction F A.toMon χ).factorIso_monoidal
    (augmentedQuotient F A χ) (augmentedQuotient_app F A χ)

end CatLib.RightModules

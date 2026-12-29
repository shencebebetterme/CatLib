/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:14:24 +08:00
-/
module

public import CatLib.FusionCategory.CondensationModel
public import CatLib.Models.SlTwo.ExtensionClasses
public import CatLib.Models.SlTwo.IsingGenerator

/-! # Connected étale algebras in Galois forms of SU(2)

The ADE rank is invariant under conjugation of scalars as well as
linear braided equivalence. We can therefore apply the rank classification
without a positivity test or a distinguished choice of root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- The ADE admissible ranks still classify all étale algebras after
conjugating the model. -/
theorem galoisExtension_classifiedBy_rank
    {ℓ : ℕ} (σ : ℂ ≃+* ℂ) {C : Type*} [Category* C]
    [FusionCategory ℂ C] [BraidedCategory C]
    (E : Witt.Model.ComparisonFrom ((wittModel ℓ).conjugate σ) C) :
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras ℂ C).FullSubcategory)
      (fun A => Nat.card (SimpleClass (RightModules A.obj.X))) (IsExtensionRank ℓ) :=
  (wittModel ℓ).classifiedBy_rank σ E (extension_classifiedBy_rank ℓ)

end CatLib.SlTwo.SU2

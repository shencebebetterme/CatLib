/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:41:52 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Subcategory
public import CatLib.FusionCategory.ImageEquivalence
public import CatLib.FusionCategory.Unitarity.HilbertEquivalence

/-! # Unitarizability descends along fully faithful tensor functors

The target may carry its dagger on an equivalent model. Corestrict the
given tensor functor to its essential image in that model, then use the
induced dagger and norm of the full fusion subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace GradedHilbert.UnitaryModel

theorem of_fullyFaithful {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [UFC D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (ff : F.FullyFaithful) : Nonempty (UnitaryModel C) := by
  let := SimpleClass.fintype ℂ D
  let S := FusionImage.classes ℂ F ff
  let h := FusionImage.property ℂ F ff
  let G := FusionImage.through ℂ F S h
  let := FusionImage.throughEquivalence ℂ F ff S h
  let := S.unitaryFusionCategory
  refine of_tensor_equivalence (E := S.Category) (IsTensorEquivalent.symm ?_)
  exact (isTensorEquivalent_iff ℂ C S.Category).mpr
    ⟨G.asEquivalence,inferInstanceAs G.Monoidal,inferInstanceAs G.Additive,
      inferInstanceAs (G.Linear ℂ)⟩

/-- No compatibility between a chosen dagger and the embedding is assumed. -/
theorem of_embedding {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [F.Linear ℂ] (ff : F.FullyFaithful)
    (h : Nonempty (UnitaryModel D)) : Nonempty (UnitaryModel C) := by
  obtain ⟨V⟩ := h
  let e := V.tensorEquivalence
  let := e.inverseMonoidal
  let := e.inverse.additive_of_preserves_binary_products
  let := CategoryTheory.Equivalence.inverseLinear ℂ e
  exact of_fullyFaithful (F ⋙ e.inverse) (ff.comp e.fullyFaithfulInverse)

end GradedHilbert.UnitaryModel
end CatLib

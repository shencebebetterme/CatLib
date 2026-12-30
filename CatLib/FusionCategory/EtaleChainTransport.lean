/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:44:59 +08:00
-/
module

public import CatLib.FusionCategory.CondensationChains
public import CatLib.FusionCategory.CondensableTransport

/-! # Transport of strict connected étale chains

Fully faithful braided functors preserve relative indices. A braided
equivalence additionally identifies the chains with prescribed initial
class, ordered indices and maximal endpoint.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]

namespace CondensableAlgebraClass

/-- Relative indices are invariant under fully faithful braided tensor functors. -/
@[simp] theorem fpIndex_mapEmbedding (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (x y : CondensableAlgebraClass k C) :
    fpIndex (mapEmbedding F ff x) (mapEmbedding F ff y) = fpIndex x y := by
  rw [fpIndex, fpIndex, fpDim_mapEmbedding, fpDim_mapEmbedding]

end CondensableAlgebraClass

namespace LinearBraidedEquivalence

variable (E : LinearBraidedEquivalence k C D)

@[simp] theorem condensableClasses_fpDim (x : CondensableAlgebraClass k C) :
    fpDim (E.condensableClasses x) = fpDim x :=
  fpDim_mapEmbedding E.equiv.functor E.equiv.fullyFaithfulFunctor x

@[simp] theorem condensableClasses_fpIndex (x y : CondensableAlgebraClass k C) :
    fpIndex (E.condensableClasses x) (E.condensableClasses y) = fpIndex x y :=
  fpIndex_mapEmbedding E.equiv.functor E.equiv.fullyFaithfulFunctor x y

/-- Transport a chain all the way to a maximal endpoint with the same
starting class up to transport and the same index at every step. -/
def terminalSeriesEquiv (x : CondensableAlgebraClass k C) (indices : List ℝ) :
    terminalSeries x indices ≃ terminalSeries (E.condensableClasses x) indices := by
  refine E.condensableClasses.seriesEquiv.subtypeEquiv ?_
  intro q
  change (_ ∧ _ ∧ _) ↔ E.condensableClasses q.head = E.condensableClasses x ∧
    IsMax (E.condensableClasses q.last) ∧
    fpIndices (q.map E.condensableClasses E.condensableClasses.strictMono) = indices
  rw [E.condensableClasses.injective.eq_iff, E.condensableClasses.isMax_apply,
    fpIndices_map _ _ _ E.condensableClasses_fpIndex]

end LinearBraidedEquivalence
end CatLib

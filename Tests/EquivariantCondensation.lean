/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:37:48 +08:00
-/
module

import CatLib.TensorCategory.Equivariantization.CosetDiagram
import CatLib.TensorCategory.Equivariantization.CosetStages
import CatLib.Models.FiniteGroupRepresentations.CosetTransitivity

/-! # Coherence and naturality for successive equivariant condensations -/

noncomputable section
open CatLib CategoryTheory CategoricalGroupAction CatLib.EquivariantObject
open scoped CatLib.EquivariantObject.SubgroupAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

#print axioms mapAugmentation_fiber
#print axioms MonoidalQuotient.projection_compareThrough
#print axioms LocalModules.descentInStages_projection
#print axioms LocalModules.eq_descentInStages
#print axioms LocalModules.restrictScalarsLaxBraided
#print axioms LocalModules.relativeCondensationForget_monoidal
#print axioms LocalModules.relativeAlgebraIso_unique
#print axioms LocalModules.relativeDiagramIso_unique
#print axioms LocalModules.postProjection_fiber
#print axioms EquivariantObject.restrictInStages_assoc
#print axioms EquivariantObject.restrictInStages_unit
#print axioms EquivariantObject.cosetRelativeNatIso
#print axioms EquivariantObject.cosetRelativeNatIso_unique
#print axioms EquivariantObject.cosetStageComparison
#print axioms EquivariantObject.cosetProjectionInStages_monoidal
#print axioms EquivariantObject.eq_cosetStageComparison
#print axioms EquivariantObject.eq_cosetChangeStage
#print axioms EquivariantObject.cosetChangeStage_comp
#print axioms EquivariantObject.freeCosetRelative
#print axioms FiniteGroupRepresentations.cosetRelativeForget_monoidal
#print axioms FiniteGroupRepresentations.freeCosetRelative

universe u
variable {k G : Type u} [Field k] [Group G] {H K : Subgroup G} (h : H ≤ K)
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [IsBraidedGroupAction G C]

example : (restrictInStages h C).hom.IsMonoidal := inferInstance

example [Finite G] {L : Subgroup G} (r : K ≤ L) :
    cosetExtension k r C ≫ cosetExtension k h C = cosetExtension k (h.trans r) C :=
  cosetExtension_comp k h C r

variable [IsAlgClosed k] [Fintype G] [NeZero (Fintype.card G : k)]

example :
    LinearBraidedEquivalence k (LocalModules (cosetAlgebra k H C).X)
      (LocalModules (cosetAlgebra k (H.subgroupOf K) C).X) :=
  cosetRelativeCondensation k h C

example :
    letI := LocalModules.restrictScalarsLaxMonoidal (cosetExtension k h C).hom
    (cosetRelativeForget k h C).hom.IsMonoidal :=
  cosetRelativeForget_monoidal k h C

example :
    MonoidallyIsomorphic (cosetCondensation k H C).equiv.functor
      (cosetCondensationInStages k h C).equiv.functor :=
  ⟨(cosetStageComparison k h C).1, (cosetStageComparison k h C).2.1⟩

example (j : (cosetCondensation k H C).equiv.functor ⟶
    (cosetCondensationInStages k h C).equiv.functor)
    (p : cosetQuotient k C H ≫ j = cosetProjectionInStages k h C) :
    IsIso j ∧ j.IsMonoidal := by
  have e := (eq_cosetStageComparison k h C j).mpr p
  subst j
  exact ⟨inferInstance, (cosetStageComparison k h C).2.1⟩

example {K' K'' : Subgroup G} (h' : H ≤ K') (h'' : H ≤ K'') :
    cosetProjectionInStages k h C ≫ (cosetChangeStage k h C h').hom ≫
      (cosetChangeStage k h' C h'').hom = cosetProjectionInStages k h'' C := by
  rw [cosetChangeStage_comp, cosetProjectionInStages_change]

example {I : Type*} [Category* I] (U : I → Subgroup G)
    (p : ∀ {i j : I}, (i ⟶ j) → U j ≤ U i) (q : ∀ i, U i ≤ K) (i : I) :
    (cosetRelativeNatIso k U p C q).app i = cosetRelativeIso k (q i) C := rfl

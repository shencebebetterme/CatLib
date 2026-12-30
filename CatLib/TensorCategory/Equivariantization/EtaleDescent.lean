/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:48:28 +08:00
-/
module

public import CatLib.FusionCategory.EtaleKernel
public import CatLib.TensorCategory.Equivariantization.SubgroupCondensation

/-! # Étale descent for an action on a completely anisotropic category

Every étale algebra is transparent. Connected étale algebras descend as
algebras to the canonical representation kernel. Their condensation
restricts the action to a subgroup, even for algebras given without a
coset presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction Limits
open scoped SubgroupAction FiniteGroupRepresentations Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] [IsBraidedGroupAction G C]
    (h : IsCompletelyAnisotropic k C) {A : EquivariantObject G C} [MonObj A]

include h in
/-- No finiteness hypothesis on the acting group is needed for transparency. -/
theorem etale_transparent (a : IsEtaleAlgebraObject A) (X : EquivariantObject G C) :
    Centralizes X A := by
  obtain ⟨V,⟨i⟩⟩ := ((RegularRep.frame k G C).essImage_iff A).mpr
    (h.etale_kernel (forget G C) a)
  exact (rep_transparent k G C V X).of_iso_right i

variable [Fintype G] [NeZero (Fintype.card G : k)]

variable (G) in
/-- The representation embedding induces an equivalence on connected
étale algebras, including the spaces of algebra homomorphisms. -/
def etaleEquivalence :
    (condensableAlgebras k (FDRep k G)).FullSubcategory ≌
      (condensableAlgebras k (EquivariantObject G C)).FullSubcategory :=
  (exact_sequence k G C).1.etaleEquivalence h

/-- If the carrier becomes a sum of units after forgetting equivariance,
one can recover the algebra as functions on a transitive group set. -/
theorem exists_cosetAlgebra_of_isSum (a : IsConnectedEtaleAlgebraObject k A)
    (t : IsSumOfTensorUnits A.obj) :
    ∃ H : Subgroup G, Nonempty (Mon.mk A ≅ cosetAlgebra k H C) := by
  have im : (repInclusion k G C).essImage A := ((RegularRep.frame k G C).essImage_iff A).mpr t
  obtain ⟨x,hx⟩ := (CondensableAlgebraClass.mapEmbedding_range_iff
    (repInclusion k G C) (repFullyFaithful k G C) a).mpr im
  obtain ⟨H,rfl⟩ := FiniteGroupRepresentations.cosetClass_surjective k x
  exact ⟨H,(CondensableAlgebraClass.of_eq_of_iff a (cosetAlgebra_etale k H C)).mp hx.symm⟩

include h in
/-- An actual isomorphism with a coset algebra is available for descent. -/
theorem exists_cosetAlgebra (a : IsConnectedEtaleAlgebraObject k A) :
    ∃ H : Subgroup G, Nonempty (Mon.mk A ≅ cosetAlgebra k H C) := by
  exact exists_cosetAlgebra_of_isSum a (h.etale_kernel (forget G C) a.1)

include h in
/-- Condensing any connected étale algebra on this equivariantization amounts
to restricting the action. The comparison on free modules is monoidal. -/
theorem condensation_is_restriction (a : IsConnectedEtaleAlgebraObject k A) :
    letI := a.1.1
    ∃ (H : Subgroup G) (E : LinearBraidedEquivalence k (LocalModules A) (EquivariantObject H C))
      (α : LocalModules.freeOn (𝟭 _) A (etale_transparent h a.1) ⋙ E.equiv.functor ≅
        restrict H C), α.hom.IsMonoidal ∧ fusionFPDim k A = H.index := by
  let := a.1.1
  obtain ⟨H,⟨i⟩⟩ := exists_cosetAlgebra h a
  let χ := (restrict H C).mapMon.map i.hom ≫ cosetCharacter k H C
  have fp : fusionFPDim k A = fusionFPDim k (cosetAlgebra k H C).X :=
    fusionFPDim_iso k ((Mon.forget _).mapIso i)
  have dim : fusionGlobalFPDim (C := EquivariantObject G C) k / fusionFPDim k A =
      fusionGlobalFPDim (C := EquivariantObject H C) k := by
    rw [fp, coset_dimension]
  let tr := etale_transparent h a.1
  have dom := dominant_restrict H C
  exact ⟨H, LocalModules.augmentedEquivalence (restrict H C) tr a dom χ dim,
    LocalModules.augmentedEquivalenceFreeIso (restrict H C) tr a dom χ dim,
    LocalModules.augmentedEquivalence_free_monoidal (restrict H C) tr a dom χ dim,
    fp.trans (fpDim_cosetAlgebra k H C)⟩

end CatLib.EquivariantObject

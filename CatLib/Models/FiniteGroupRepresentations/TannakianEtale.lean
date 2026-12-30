/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:06:05 +08:00
-/
module

public import CatLib.FusionCategory.FreeTransport
public import CatLib.Models.FiniteGroupRepresentations.CosetCondensation
public import CatLib.TensorCategory.Tannaka.Reconstruction

/-! # Connected étale algebras in Tannakian categories

A chosen ordinary representation model identifies connected étale classes
with conjugacy classes of subgroups. The subgroup index is the dimension of
the algebra, and the subgroup itself presents the local category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CondensableAlgebraClass FiniteGroupRepresentations
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C]

namespace LinearBraidedEquivalence
variable [BraidedCategory C] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]
    (E : LinearBraidedEquivalence k C (FDRep k G))

/-- The subgroup invariant relative to a chosen braided representation model. -/
def subgroupClasses : CondensableAlgebraClass k C ≃o (SubgroupConjugacyClass G)ᵒᵈ :=
  E.condensableClasses.trans (etaleClasses k G)

theorem subgroupClasses_eq_iff (a : CondensableAlgebraClass k C) (H : Subgroup G) :
    E.subgroupClasses a = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H) ↔
      E.condensableClasses a = cosetClass k H := by
  rw [← etaleClasses_cosetClass k G H]
  exact (etaleClasses k G).injective.eq_iff

theorem subgroupClassification :
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras k C).FullSubcategory)
      (fun A => E.subgroupClasses (ThinSkeleton.mk A)) (fun _ => True) :=
  ClassifiedBy.ofLabels E.subgroupClasses.toEquiv fun _ => rfl

include E in
theorem card_etale :
    Nat.card (CondensableAlgebraClass k C) = Nat.card (SubgroupConjugacyClass G) :=
  Nat.card_congr E.subgroupClasses.toEquiv

variable {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) (H : Subgroup G)

theorem subgroup_index
    (h : E.subgroupClasses (of ha) = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H)) :
    fusionFPDim k A = H.index := by
  have e := congrArg fpDim ((E.subgroupClasses_eq_iff _ _).mp h)
  rw [fpDim_cosetClass] at e
  exact (fpDim_mapEmbedding E.equiv.functor E.equiv.fullyFaithfulFunctor (of ha)).symm.trans e

attribute [local instance] precomposeBraided subgroup_nonzero

include E in
omit [Finite G] [NeZero (Nat.card G : k)] [IsAlgClosed k] in
theorem model_transparent (Y X : C) : Centralizes X Y :=
  (centralizes_map_iff E.equiv.functor X Y).mp (centralizes_of_symmetric _ _)

/-- In a chosen ordinary group model the free functor for any connected
étale algebra is subgroup restriction, with its tensor structure. -/
theorem subgroup_restriction
    (h : E.subgroupClasses (of ha) = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H)) :
    letI := ha.1.1
    ∃ (R : LinearBraidedEquivalence k (LocalModules A) (FDRep k H))
      (e : LocalModules.freeOn (𝟭 C) A (E.model_transparent A) ⋙ R.equiv.functor ≅
        E.equiv.functor ⋙ restrict k H), e.hom.IsMonoidal := by
  let := ha.1.1
  obtain ⟨i⟩ := (of_eq_of_iff (ha.map E.equiv.functor E.equiv.fullyFaithfulFunctor)
    (cosetAlgebra_etale k G H)).mp ((E.subgroupClasses_eq_iff _ _).mp h)
  let R := E.condensationEquivalence (B := (cosetAlgebra k G H).X) ha.1.2 i
  let L := LocalModules.freeOn (𝟭 C) A (E.model_transparent A)
  let T := cosetCondensation k H
  obtain ⟨a,ma⟩ := E.condensationFree ha.1.2 i (E.model_transparent A) (coset_transparent k H)
  let b : L ⋙ (R.equiv.functor ⋙ T.equiv.functor) ≅ E.equiv.functor ⋙ restrict k H :=
    (Functor.associator L R.equiv.functor T.equiv.functor).symm ≪≫
      Functor.isoWhiskerRight a T.equiv.functor ≪≫
      Functor.associator E.equiv.functor (freeCoset k H) T.equiv.functor ≪≫
      Functor.isoWhiskerLeft E.equiv.functor (freeCosetLocal k H)
  have mb : b.hom.IsMonoidal := by
    simp only [b,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  exact ⟨R.trans T,b,mb⟩

theorem subgroup_condensation
    (h : E.subgroupClasses (of ha) = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H)) :
    letI := ha.1.1
    Nonempty (LinearBraidedEquivalence k (LocalModules A) (FDRep k H)) := by
  let := ha.1.1
  obtain ⟨R,_⟩ := E.subgroup_restriction ha H h
  exact ⟨R⟩

include E ha in
theorem exists_subgroup_condensation :
    letI := ha.1.1
    ∃ K : Subgroup G, E.condensableClasses (of ha) = cosetClass k K ∧
      fusionFPDim k A = K.index ∧
      Nonempty (LinearBraidedEquivalence k (LocalModules A) (FDRep k K)) := by
  obtain ⟨K,eq⟩ := cosetClass_surjective k (E.condensableClasses (of ha))
  have h := (E.subgroupClasses_eq_iff _ _).mpr eq.symm
  exact ⟨K,eq.symm,E.subgroup_index ha K h,E.subgroup_condensation ha K h⟩

end LinearBraidedEquivalence

/-- Every Tannakian category admits a single presentation realizing the
subgroup classification and every local module category at once. -/
theorem IsTannakian.etale_classification [CharZero k] [SymmetricCategory C] (h : IsTannakian k C) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G)
      (e : CondensableAlgebraClass k C ≃o (SubgroupConjugacyClass G)ᵒᵈ),
      ∀ (A : C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A) (H : Subgroup G),
        e (of ha) = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H) →
        letI := ha.1.1
        fusionFPDim k A = H.index ∧
          Nonempty (LinearBraidedEquivalence k (LocalModules A) (FDRep k H)) := by
  obtain ⟨G,g,fin,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k C).mp h
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact ⟨G,g,fin,E.subgroupClasses,fun A _ ha H eq =>
    ⟨E.subgroup_index ha H eq,E.subgroup_condensation ha H eq⟩⟩

end CatLib

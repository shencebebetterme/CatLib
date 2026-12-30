/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:06:05 +08:00
-/
module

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
set_option maxHeartbeats 700000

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
  rw [condensableClasses_of, fpDim_of, fpDim_cosetClass] at e
  exact (fusionFPDim_map k E.equiv.functor
    (fun _ _ => (Functor.Monoidal.μIso _ _ _).symm)
    (Functor.Monoidal.εIso _).symm A).symm.trans e

theorem subgroup_condensation
    (h : E.subgroupClasses (of ha) = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H)) :
    letI := ha.1.1
    Nonempty (LinearBraidedEquivalence k (LocalModules A) (FDRep k H)) := by
  let := ha.1.1
  obtain ⟨i⟩ := E.localModules_of_class_eq ha (cosetAlgebra_etale k G H)
    ((E.subgroupClasses_eq_iff _ _).mp h)
  exact ⟨i.trans (cosetCondensation k H)⟩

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

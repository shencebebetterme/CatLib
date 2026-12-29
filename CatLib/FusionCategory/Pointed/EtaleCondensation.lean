/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:42:37 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.EtaleReduction
public import CatLib.FusionCategory.Pointed.Isometry
import CatLib.TensorCategory.SimpleGroup.Properties

/-! # Braided equivalence after pointed condensation

A connected étale algebra of support `H` gives the pointed braided category
of the orthogonal quotient `Hᗮ / H`. The equivalence sends each free local
module to the homogeneous line of the corresponding coset. The statement
is valid for degenerate as well as nondegenerate ambient braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A)
local notation "Q" => fusionForm k C
local notation "P" => PreMetricForm.perp Q (invertibleSupport ha)
local notation "R" => PreMetricForm.Reduction Q (invertibleSupport ha)
local notation "L" => LocalModules A

/-- Fix any representative of the abelian 3-cocycle class of the reduction.
The equivalence is linear and braided, with its action on free local modules
specified before passing to isomorphism classes. -/
theorem local_equivalence_delta :
    letI := finiteUnits k C
    ∀ v : cocycles R kˣ, (∀ z, v.val.2 z z = ha.invertibleSupport_isIsotropic.reduction.q z) →
      ∃ E : LinearBraidedEquivalence k L (TensorCategory.VecG k (AbelianThreeCocycle.associator v)),
        ∀ x : P, Nonempty (E.equiv.functor.obj (ha.localLine x) ≅
          TensorCategory.VecG.single k (AbelianThreeCocycle.associator v) (QuotientGroup.mk x)) := by
  let := finiteUnits k C
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k L
  intro v d
  let e := ha.localReductionEquiv
  have hx := (units_groupOfSimples k L).comp_mulEquiv e
  have hq (z : R) : (β_ (rep (e z)) (rep (e z))).hom = (v.val.2 z z : k) • 𝟙 _ := by
    rw [self_fusionForm k L, d, ← ha.localReductionEquiv_q z]
  obtain ⟨E,t⟩ := exists_equivalence_delta (C := L) v _ hx hq
  refine ⟨E,fun x => ?_⟩
  let a : ha.localLine x ≅ rep (e (QuotientGroup.mk x)) :=
    (fromSkeletonToSkeletonIso _).symm
  exact ⟨E.equiv.functor.mapIso a ≪≫ (t (QuotientGroup.mk x)).some⟩

/-- Existence of the graded model, including the cocycle with the required
diagonal. No presentation of the ambient category is part of the input. -/
theorem local_braided_presentation :
    letI := finiteUnits k C
    ∃ v : cocycles R kˣ, (∀ z, v.val.2 z z = ha.invertibleSupport_isIsotropic.reduction.q z) ∧
      ∃ E : LinearBraidedEquivalence k L (TensorCategory.VecG k (AbelianThreeCocycle.associator v)),
        ∀ x : P, Nonempty (E.equiv.functor.obj (ha.localLine x) ≅
          TensorCategory.VecG.single k (AbelianThreeCocycle.associator v) (QuotientGroup.mk x)) := by
  let := finiteUnits k C
  obtain ⟨v,d⟩ := exists_cocycle ha.invertibleSupport_isIsotropic.reduction.toQuadraticForm
  exact ⟨v,d,ha.local_equivalence_delta v d⟩

variable {D : Type*} [Category* D] [PointedFusionCategory k D] [BraidedCategory D]

/-- Comparison to an arbitrary pointed model, with a prescribed labeling
of its simple objects by cosets. -/
theorem local_equivalence_on_cosets :
    letI := finiteUnits k C
    letI := finiteUnits k D
    ∀ e : R ≃* (Skeleton D)ˣ,
      (∀ z, (fusionForm k D).q (e z) = ha.invertibleSupport_isIsotropic.reduction.q z) →
      ∃ E : LinearBraidedEquivalence k L D, ∀ x : P,
        Nonempty (E.equiv.functor.obj (ha.localLine x) ≅ rep (e (QuotientGroup.mk x))) := by
  let := finiteUnits k C
  let := finiteUnits k D
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k L
  intro e d
  let f := ha.localReductionEquiv.symm.trans e
  have h (x) : (fusionForm k L).q x = (fusionForm k D).q (f x) := by
    obtain ⟨z,rfl⟩ := ha.localReductionEquiv.surjective x
    rw [ha.localReductionEquiv_q, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, d]
  obtain ⟨E,t⟩ := (exists_equivalence_on_units_iff (k := k) (C := L) (D := D) f).mpr h
  refine ⟨E,fun x => ?_⟩
  let z : R := QuotientGroup.mk x
  let a : ha.localLine x ≅ rep (ha.localReductionEquiv z) :=
    (fromSkeletonToSkeletonIso _).symm
  have b := t (ha.localReductionEquiv z)
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at b
  exact ⟨E.equiv.functor.mapIso a ≪≫ b.some⟩

/-- The reduced form is a complete invariant of the resulting pointed
braided category under linear braided equivalences. -/
theorem local_braided_equivalent_iff :
    letI := finiteUnits k C
    letI := finiteUnits k D
    Nonempty (LinearBraidedEquivalence k L D) ↔
      Nonempty (ha.invertibleSupport_isIsotropic.reduction.asQuadraticMap.IsometryEquiv
        (fusionForm k D).asQuadraticMap) := by
  let := finiteUnits k C
  let := finiteUnits k D
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let := finiteUnits k L
  rw [PreMetricForm.isometry_iff]
  constructor
  · intro h
    obtain ⟨e,d⟩ := (PreMetricForm.isometry_iff _ _).mp (braided_equivalent_iff_isometry.mp h)
    exact ⟨ha.localReductionEquiv.trans e, fun z =>
      (d (ha.localReductionEquiv z)).trans (ha.localReductionEquiv_q z)⟩
  · rintro ⟨e,d⟩
    exact (ha.local_equivalence_on_cosets e d).nonempty

/-- Rank of the actual category of local modules. -/
theorem rank_localModules :
    letI := finiteUnits k C
    Nat.card (SimpleClass L) = Nat.card R := by
  let := finiteUnits k C
  let := ha.localPointedFusion
  let := ha.localPointedFusion.rigid
  let : Simple (𝟙_ L) := FusionCategory.simpleUnit k
  exact Nat.card_congr ((simpleClassEquivTensorUnits ha.pointed_localModules).trans
    ha.localReductionEquiv.symm.toEquiv)

end CatLib.IsConnectedEtaleAlgebraObject

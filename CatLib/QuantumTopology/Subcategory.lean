/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:55:04 +08:00
-/
module
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.BraidedAutoequivalence

public import CatLib.FusionCategory.MugerLattice
public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.FusionCategory.Dimension.IntrinsicNonzero
public import CatLib.QuantumTopology.RibbonMatrix
public import CatLib.FusionCategory.Subcategory
public import CatLib.TensorCategory.ModularSubcategory
public import CatLib.TensorCategory.Nondegenerate
import CatLib.TensorCategory.DoubleCentralizerBraided

/-! # Full fusion subcategories and their restricted twists -/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]

/-- In the normalized loop criterion it suffices that the intrinsic
dimension be nonzero. No ribbon structure is required. -/
theorem nondegenerate_iff_of_ne_zero (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [BraidedFusionCategory k C] (h : TensorCategory.globalDim k C ≠ 0) :
    CatLib.TensorCategory.IsNondegenerate k C ↔ IsMugerNondegenerate C := by
  let := AdmitsFusion.ofExisting k C
  exact (CatLib.TensorCategory.isNondegenerate_iff_hasTrivialMugerCenter_of_ne_zero k h).trans hasTrivialMugerCenter_iff_isMugerNondegenerate

theorem nondegenerate_iff (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [BraidedFusionCategory k C] :
    CatLib.TensorCategory.IsNondegenerate k C ↔ IsMugerNondegenerate C :=
  nondegenerate_iff_of_ne_zero k C (FusionCategory.intrinsicDim_ne_zero k C)

variable [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

theorem fusionSubcategory :
    letI := AdmitsFusion.ofExisting k C
    CatLib.TensorCategory.IsFusionSubcategory k S.property := by
  let := AdmitsFusion.ofExisting k C
  refine { (inferInstance : S.property.IsMonoidal) with
    of_retract := fun e h => S.property.prop_of_mono e.i h
    prop_biprod := ?_ }
  intro X Y b hb hx hy
  exact S.property.prop_of_iso ((limit.isLimit _).conePointUniqueUpToIso hb.isLimit)
    (S.property.prop_prod X Y hx hy)

omit [Fintype (SimpleClass C)] in
theorem centralizer_eq : S.centralizer.property = CatLib.braidedCentralizer S.property :=
  centralizerClasses_property k S.property

theorem restrictTwist (r : RibbonStructure C) :
    CatLib.TensorCategory.restrictTwist S.property r.θ = (S.restrictRibbon r).θ := rfl

private theorem pairing_eq {D : Type*} [Category* D] [MonoidalCategory D] {X Y : D}
    {p q : ExactPairing X Y} (h : p.coevaluation' = q.coevaluation')
    (e : p.evaluation' = q.evaluation') : p = q := by
  cases p
  cases q
  cases h
  cases e
  rfl

/-- The inherited cups and caps agree with the ones obtained by
transport along the fully faithful inclusion. -/
theorem rightRigid_eq (h : ∀ X : C, S.property X → S.property Xᘁ) :
    S.property.rightRigidFullSubcategory h = (inferInstance : RightRigidCategory S.Category) := by
  apply congrArg (@RightRigidCategory.mk S.Category _ _)
  funext X
  apply congrArg (@HasRightDual.mk S.Category _ _ X (Xᘁ : S.Category))
  apply pairing_eq
  · exact ObjectProperty.hom_ext _ (S.coevaluation_hom X).symm
  · exact ObjectProperty.hom_ext _ (S.evaluation_hom X).symm

theorem modularSubcategory_iff (r : RibbonStructure C) :
    CatLib.TensorCategory.IsModularSubcategory k r.θ S.property ↔ (S.restrictRibbon r).IsModular k := by
  let := BraidedFusionCategory.ofExisting k S.Category
  let := AdmitsFusion.ofExisting k C
  rw [← modularCriterion]
  constructor
  · rintro ⟨_, _, _, d, h⟩
    rw [rightRigid_eq S d] at h
    exact h
  · intro h
    let e := fusionSubcategory S
    refine ⟨e.toIsMonoidal, e.toIsStableUnderRetracts, e.prop_biprod, fun _ => S.rightDual_mem, ?_⟩
    rw [rightRigid_eq S]
    exact h

end CatLib.QuantumTopology

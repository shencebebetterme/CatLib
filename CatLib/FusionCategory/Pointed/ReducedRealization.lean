/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:34:57 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InvertibleEtale
public import CatLib.FusionCategory.Pointed.EtaleReduction
public import CatLib.GroupTheory.PreMetricTower

/-! # Realizing the reduction of the invertible group

An isotropic subgroup of the invertibles of a braided fusion category
may be condensed inside the maximal pointed subcategory. The invertible
objects in the resulting pointed category of local modules form the
orthogonal quotient, with its descended quadratic form.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory PointedBraiding ClosedSimpleClasses
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "P" => ClosedSimpleClasses.Category (invertibles k C)
local notation "Q" => fusionForm k C

/-- Recognize a pointed condensation by its ambient support. No
characteristic assumption is needed when the algebra is given. -/
theorem localForm_of_support (H : letI := finiteUnits k C; (Q).IsotropicSubgroups)
    {A : P} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A)
    (h : a.invertibleSupport = H.val.comap (invertibleUnitsEquiv k C).toMonoidHom) :
    letI := finiteUnits k C
    letI := PointedFusionCategory.ofExisting k P (invertibles_pointed k C)
    letI := a.1.1
    letI := a.localPointedFusion
    letI := finiteUnits k (LocalModules A)
    Nonempty (H.property.reduction.asQuadraticMap.IsometryEquiv
      (fusionForm k (LocalModules A)).asQuadraticMap) := by
  let := finiteUnits k C
  let := PointedFusionCategory.ofExisting k P (invertibles_pointed k C)
  let := finiteUnits k P
  let := a.1.1
  let := a.localPointedFusion
  let := finiteUnits k (LocalModules A)
  let e := invertibleUnitsEquiv k C
  obtain ⟨f,hf,_⟩ := a.invertibleSupport_isIsotropic.reduction_of_surjective
    H.property e.toMonoidHom e.surjective (raw_map (k := k) (invertibles k C).property.ι)
      (fun x => by rw [h]; rfl)
  rw [PreMetricForm.isometry_iff]
  refine ⟨f.symm.trans a.localReductionEquiv, fun x => ?_⟩
  exact (a.localReductionEquiv_q (f.symm x)).trans
    ((hf (f.symm x)).symm.trans (congrArg H.property.reduction.q (f.apply_symm_apply x)))

/-- The isotropic reduction is realized by local modules of a
connected étale algebra of the prescribed support exactly when its
subgroup order is nonzero in the ground field. -/
theorem exists_pointed_reduction_iff
    (H : letI := finiteUnits k C; (Q).IsotropicSubgroups) :
    (∃ A : P, ∃ _ : MonObj A, ∃ a : IsConnectedEtaleAlgebraObject k A,
      a.invertibleSupport = H.val.comap (invertibleUnitsEquiv k C).toMonoidHom ∧
      (letI := finiteUnits k C
       letI := PointedFusionCategory.ofExisting k P (invertibles_pointed k C)
       letI := a.1.1
       letI := a.localPointedFusion
       letI := finiteUnits k (LocalModules A)
       Nonempty (H.property.reduction.asQuadraticMap.IsometryEquiv
         (fusionForm k (LocalModules A)).asQuadraticMap))) ↔
      (Nat.card H.val : k) ≠ 0 := by
  let := finiteUnits k C
  rw [← mem_range_pointedSupport_iff]
  constructor
  · rintro ⟨A,m,a,h,_⟩
    exact ⟨of a, (pointedSupport_eq_iff _ H).mpr h⟩
  rintro ⟨x,hx⟩
  obtain ⟨A,rfl⟩ := Quotient.exists_rep x
  have a : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have h := (pointedSupport_eq_iff (of a) H).mp hx
  exact ⟨_,_,a,h,localForm_of_support H a h⟩

/-- In characteristic zero the equivalence of isotropic subgroups
with algebra classes specifies the realized class. -/
theorem exists_pointed_reduction [CharZero k]
    (H : letI := finiteUnits k C; (Q).IsotropicSubgroups) :
    ∃ A : P, ∃ _ : MonObj A, ∃ a : IsConnectedEtaleAlgebraObject k A,
      of a = pointedIsotropicEquiv k C H ∧
      (letI := finiteUnits k C
       letI := PointedFusionCategory.ofExisting k P (invertibles_pointed k C)
       letI := a.1.1
       letI := a.localPointedFusion
       letI := finiteUnits k (LocalModules A)
       Nonempty (H.property.reduction.asQuadraticMap.IsometryEquiv
         (fusionForm k (LocalModules A)).asQuadraticMap)) := by
  let := finiteUnits k C
  obtain ⟨A,m,a,h,t⟩ := (exists_pointed_reduction_iff H).mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨A,m,a,(pointedSupport k C).injective ?_,t⟩
  exact ((pointedSupport_eq_iff (of a) H).mpr h).trans
    ((pointedIsotropicEquiv k C).symm_apply_apply H).symm

end CatLib.CondensableAlgebraClass

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:38:20 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InducedUnits
public import CatLib.FusionCategory.CentralizesSupport
public import CatLib.TensorCategory.Condensation.FreeBraiding

/-! # Quadratic form on induced local lines

The self-crossing on any induced local line is its original crossing.
For algebras with invertible support, induction is defined on the
orthogonal subgroup. It realizes the full reduction when the ordinary
invertible modules lift from the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A)
local notation "Q" => fusionForm k C
local notation "P" => PreMetricForm.perp Q (invertibleSupport ha)
local notation "T" => rightModuleMonad A
local notation "L" => LocalModules A

omit [IsAlgClosed k] in
theorem centralizingUnits_le_perp :
    letI := finiteUnits k C
    centralizingUnits A ≤ (P) := by
  let := finiteUnits k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  intro x c
  rw [mem_centralizingUnits] at c
  rw [PreMetricForm.mem_perp]
  intro y hy
  obtain ⟨j,hj⟩ := (ha.mem_invertibleSupport y).mp hy
  let : Simple (rep y) := (invertible y).simple
  obtain ⟨t,ht⟩ := (IsMultifusionCategory.semisimple (k := k) A).simple_map_retract hj
  exact (centralizes_rep_iff k C x y).mp (c.symm.of_retract ⟨j,t,ht⟩).symm

theorem centralizingUnits_eq_perp (p : pointedSubcategory A) :
    letI := finiteUnits k C
    centralizingUnits A = (P) := by
  let := finiteUnits k C
  let := SimpleClass.fintype k C
  rw [← ClosedSimpleClasses.invertibles_property k C] at p
  apply le_antisymm ha.centralizingUnits_le_perp
  intro x perp
  rw [PreMetricForm.mem_perp] at perp
  apply (centralizes_iff_forall_occurring k).mpr
  intro i j hj
  let y := ((isTensorInvertible_iff_isUnit i.rep).mp (p i ⟨j,hj⟩)).unit
  let e : i.rep ≅ rep y := (fromSkeletonToSkeletonIso _).symm
  have mem := (ha.mem_invertibleSupport_of_iso e).mpr ⟨j,hj⟩
  exact ((centralizes_rep_iff k C x y).mpr (perp y mem)).of_iso_right e.symm

variable [IsCommMonObj A]

/-- On the actual balanced tensor product the original braiding scalar survives. -/
theorem centralLine_braiding (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] (x : centralizingUnits A) :
    letI := finiteUnits k C
    (β_ (centralLine A x) (centralLine A x)).hom = ((fusionForm k C).q x.val : k) • 𝟙 _ := by
  let := finiteUnits k C
  let X := rep x.val
  let M := centralLine A x
  apply (IsLocalModule A).ι.map_injective
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  change RightModules.localCrossing ((rightModuleMonad A).free.obj X)
    ((rightModuleMonad A).free.obj X) M.property =
    ((fusionForm k C).q x.val : k) • 𝟙 ((rightModuleMonad A).free.obj X ⊗
      (rightModuleMonad A).free.obj X)
  apply (cancel_epi (Functor.OplaxMonoidal.δ (rightModuleMonad A).free X X)).mp
  rw [RightModules.freeCotensorator_crossing, self_fusionForm k C x.val,
    Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

theorem centralInduction_q (x : centralizingUnits A) :
    letI := finiteUnits k C
    letI := LocalModules.braidedFusion k A ha
    letI := finiteUnits k L
    (fusionForm k L).q (ha.centralInduction x) = (Q).q x.val := by
  let := finiteUnits k C
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let := finiteUnits k L
  let : Simple (𝟙_ L) := FusionCategory.simpleUnit k
  let Y := centralLine A x
  have inv : IsTensorInvertible Y :=
    (isTensorInvertible_iff_isUnit _).mpr (ha.centralInduction x).isUnit
  let : Simple (Y ⊗ Y) := (inv.tensor inv).simple
  let e : Y ≅ rep (ha.centralInduction x) := (fromSkeletonToSkeletonIso Y).symm
  exact Units.ext (smul_left_injective k (id_nonzero (Y ⊗ Y))
    ((self_spec_of_iso (hasScalarEnd_unit k (C := L)) e).symm.trans (centralLine_braiding k A x)))

variable (p : pointedSubcategory A)
local notation "φ" => Units.map (Skeleton.monoidHom (Monad.free (rightModuleMonad A)))

def perpInduction (p : pointedSubcategory A) :
    letI := finiteUnits k C
    P →* (Skeleton L)ˣ :=
  letI := finiteUnits k C
  ha.centralInduction.comp (Subgroup.inclusion (ha.centralizingUnits_eq_perp p).ge)

theorem perpInduction_ker :
    letI := finiteUnits k C
    (ha.perpInduction p).ker = ha.invertibleSupport.subgroupOf P := by
  let := finiteUnits k C
  ext x
  let z : centralizingUnits A := ⟨x.val,(ha.centralizingUnits_eq_perp p).ge x.property⟩
  change z ∈ ha.centralInduction.ker ↔ _
  rw [ha.centralInduction_ker]
  rfl

theorem perpInduction_surjective (surj : Function.Surjective (φ)) :
    letI := finiteUnits k C
    Function.Surjective (ha.perpInduction p) := by
  let := finiteUnits k C
  intro y
  obtain ⟨x,hx⟩ := ha.centralInduction_surjective surj y
  exact ⟨⟨x.val,ha.centralizingUnits_le_perp x.property⟩,hx⟩

def localUnitsReduction (p : pointedSubcategory A) (surj : Function.Surjective (φ)) :
    letI := finiteUnits k C
    (Q).Reduction ha.invertibleSupport ≃* (Skeleton L)ˣ :=
  letI := finiteUnits k C
  (QuotientGroup.quotientMulEquivOfEq (ha.perpInduction_ker p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (ha.perpInduction_surjective p surj))

@[simp] theorem localUnitsReduction_mk (surj : Function.Surjective (φ)) :
    letI := finiteUnits k C
    ∀ x : P, ha.localUnitsReduction p surj (QuotientGroup.mk x) = ha.perpInduction p x :=
  fun _ => rfl

theorem localUnitsReduction_q (surj : Function.Surjective (φ)) :
    letI := finiteUnits k C
    letI := LocalModules.braidedFusion k A ha
    letI := finiteUnits k L
    ∀ x, (fusionForm k L).q (ha.localUnitsReduction p surj x) =
      ha.invertibleSupport_isIsotropic.reduction.q x := by
  let := finiteUnits k C
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let := finiteUnits k L
  intro x
  refine QuotientGroup.induction_on x ?_
  intro y
  rw [ha.localUnitsReduction_mk,PreMetricForm.IsIsotropic.reduction_mk]
  exact ha.centralInduction_q ⟨y.val,(ha.centralizingUnits_eq_perp p).ge y.property⟩

end CatLib.IsConnectedEtaleAlgebraObject

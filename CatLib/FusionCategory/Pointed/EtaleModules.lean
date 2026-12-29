/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:38:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.FusionCategory.Pointed.EtaleSupport
public import CatLib.FusionCategory.CentralizesSupport
public import CatLib.FusionCategory.EssentialImage
public import CatLib.TensorCategory.Condensation.FreeLocal

/-! # Simple modules over a connected étale algebra in a pointed category

Every simple module is free on an invertible object. Its isomorphism
class depends only on the coset modulo the support. The dyslectic modules
come from the orthogonal complement, even for a degenerate braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory PointedBraiding FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A)
local notation "T" => rightModuleMonad A

include ha in
/-- Adjunction sends an invertible constituent of the carrier to an
isomorphism from its free module. -/
theorem exists_free_iso (Y : RightModules A) [Simple Y] :
    ∃ x : (Skeleton C)ˣ, Nonempty ((T).free.obj (rep x) ≅ Y) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  have nz : ∃ (i : SimpleClass C) (j : i.rep ⟶ Y.A), j ≠ 0 := by
    by_contra! none
    apply id_nonzero Y
    apply Monad.Algebra.Hom.ext
    change 𝟙 Y.A = 0
    exact hom_ext_from_simple k (fun i j => by rw [none i j, Limits.zero_comp, Limits.zero_comp])
  obtain ⟨i,j,nj⟩ := nz
  obtain ⟨x,⟨e⟩,_⟩ := (units_groupOfSimples k C).2.1 i.rep inferInstance
  let : Simple (𝟙_ (RightModules A)) := FusionCategory.simpleUnit k
  let : Simple ((T).free.obj (rep x)) := ((invertible x).map (T).free).simple
  let f := adjointHomLinearEquiv k (T).adj (rep x) Y
  have ne : f (e.inv ≫ j) ≠ 0 :=
    f.map_ne_zero_iff.mpr fun z => nj ((cancel_epi e.inv).mp (z.trans Limits.comp_zero.symm))
  let := isIso_of_hom_simple ne
  exact ⟨x,⟨asIso (f (e.inv ≫ j))⟩⟩

include ha in
/-- The entire right module category is pointed. -/
theorem pointed_rightModules :
    letI := ha.1.1
    IsPointedTensorCategory (C := RightModules A) := by
  let := ha.1.1
  intro Y sy
  obtain ⟨x,⟨e⟩⟩ := ha.exists_free_iso Y
  exact ((invertible x).map (T).free).of_iso e

/-- Free induction identifies the group of simple right modules with
the quotient of the original group by the support. -/
def rightModuleEquiv :
    letI := ha.1.1
    (Skeleton C)ˣ ⧸ ha.invertibleSupport ≃* (Skeleton (RightModules A))ˣ := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let : Simple (𝟙_ (RightModules A)) := FusionCategory.simpleUnit k
  refine QuotientGroup.quotientKerEquivOfSurjective
    (Units.map (Skeleton.monoidHom (T).free)) ?_
  intro y
  let : Simple (rep y) := (invertible y).simple
  obtain ⟨x,⟨e⟩⟩ := ha.exists_free_iso (rep y)
  exact ⟨x,Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩).trans
    (toSkeleton_fromSkeleton_obj y.val))⟩

@[simp] theorem rightModuleEquiv_mk (x : (Skeleton C)ˣ) :
    letI := ha.1.1
    (ha.rightModuleEquiv (QuotientGroup.mk x)).val = toSkeleton ((T).free.obj (rep x)) := rfl

variable [IsAlgClosed k]

/-- Centralization of the algebra object tests exactly the orthogonality
conditions against its invertible support. -/
theorem centralizes_iff_mem_perp (x : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    Centralizes (rep x) A ↔ x ∈ (fusionForm k C).perp ha.invertibleSupport := by
  let := finiteUnits k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  rw [PreMetricForm.mem_perp]
  constructor
  · intro c y hy
    obtain ⟨j,hj⟩ := (ha.mem_invertibleSupport y).mp hy
    let : Simple (rep y) := (invertible y).simple
    obtain ⟨t,ht⟩ := (IsMultifusionCategory.semisimple (k := k) A).simple_map_retract hj
    exact (centralizes_rep_iff k C x y).mp (c.symm.of_retract ⟨j,t,ht⟩).symm
  · intro perp
    apply (centralizes_iff_forall_occurring k).mpr
    intro i j hj
    obtain ⟨y,⟨e⟩,_⟩ := (units_groupOfSimples k C).2.1 i.rep inferInstance
    have mem := (ha.mem_invertibleSupport_of_iso e).mpr ⟨j,hj⟩
    exact ((centralizes_rep_iff k C x y).mpr (perp y mem)).of_iso_right e.symm

/-- Orthogonality of a label is necessary and sufficient for the free
module on that label to be local. -/
theorem free_local_iff_mem_perp (x : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    IsLocalModule A ((T).free.obj (rep x)) ↔ x ∈ (fusionForm k C).perp ha.invertibleSupport := by
  let := ha.1.1
  exact (isLocalModule_free_iff A (rep x)).trans (ha.centralizes_iff_mem_perp x)

/-- The actual free local module on an orthogonal label. -/
def localLine :
    letI := finiteUnits k C
    (fusionForm k C).perp ha.invertibleSupport → LocalModules A :=
  fun x => ⟨(T).free.obj (rep x.val), (ha.free_local_iff_mem_perp x.val).mpr x.property⟩

/-- These local lines exhaust the simple objects of the local module category. -/
theorem exists_localLine_iso (Y : LocalModules A) [Simple Y] :
    letI := finiteUnits k C
    ∃ x, Nonempty (ha.localLine x ≅ Y) := by
  let := finiteUnits k C
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let : Simple Y.obj := FusionImage.simple k (IsLocalModule A).ι (IsLocalModule A).fullyFaithfulι Y
  obtain ⟨x,⟨e⟩⟩ := ha.exists_free_iso Y.obj
  let : IsIso e.hom.f := (T).forget.map_isIso e.hom
  have loc := isLocalModule_of_mono e.hom Y.property
  exact ⟨⟨x,(ha.free_local_iff_mem_perp x).mp loc⟩,⟨(IsLocalModule A).isoMk e⟩⟩

end CatLib.IsConnectedEtaleAlgebraObject

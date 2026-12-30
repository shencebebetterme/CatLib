/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:35:49 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.CategoryTheory.Monoidal.InvertibleReflection
public import CatLib.FusionCategory.Pointed.CentralizingUnits
public import CatLib.FusionCategory.Pointed.EtaleSupport
public import CatLib.FusionCategory.EssentialImage
public import CatLib.TensorCategory.Condensation.FreeLocal

/-! # Lines induced by a connected étale algebra

An invertible class induces a simple right module. It gives a prescribed
simple module exactly when the underlying object contains that line.
Restriction to lines centralizing the algebra detects the local image.
Neither the source nor the target needs to be pointed.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory PointedBraiding FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
local notation "T" => rightModuleMonad A
local notation "L" => LocalModules A
local notation "U" => (Skeleton C)ˣ
local notation "V" => (Skeleton (RightModules A))ˣ

include ha in
/-- Invertible constituents of the carrier are precisely the lines
whose induction gives the prescribed simple module. -/
theorem free_iso_iff_occurs (x : U) (Y : RightModules A) [Simple Y] :
    Nonempty ((T).free.obj (rep x) ≅ Y) ↔ ∃ j : rep x ⟶ Y.A, j ≠ 0 := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let : Simple (𝟙_ (RightModules A)) := FusionCategory.simpleUnit k
  let : Simple ((T).free.obj (rep x)) := ((invertible x).map (T).free).simple
  let f := adjointHomLinearEquiv k (T).adj (rep x) Y
  constructor
  · rintro ⟨e⟩
    exact ⟨f.symm e.hom, f.symm.map_ne_zero_iff.mpr ((isIso_iff_nonzero _).mp inferInstance)⟩
  · rintro ⟨j,nj⟩
    let := isIso_of_hom_simple (f.map_ne_zero_iff.mpr nj)
    exact ⟨asIso (f j)⟩

variable [IsCommMonObj A]
local notation "φ" => Units.map (Skeleton.monoidHom (Monad.free (rightModuleMonad A)))

include ha in
theorem mem_range_rightUnits (y : V) :
    y ∈ (φ).range ↔ ∃ x : U, ∃ j : rep x ⟶ (rep y).A, j ≠ 0 := by
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let : Simple (𝟙_ (RightModules A)) := FusionCategory.simpleUnit k
  let : Simple (rep y) := (invertible y).simple
  change (∃ x, (φ) x = y) ↔ _
  apply exists_congr
  intro x
  rw [← ha.free_iso_iff_occurs]
  exact Units.ext_iff.trans (by
    change toSkeleton ((T).free.obj (rep x)) = y.val ↔ _
    exact (iff_of_eq (congrArg (toSkeleton ((T).free.obj (rep x)) = ·)
      (toSkeleton_fromSkeleton_obj y.val).symm)).trans toSkeleton_eq_toSkeleton_iff)

/-- Cosets of the support give all invertible right modules whenever
the indicated induction map is onto. -/
def rightUnitsEquiv (surj : Function.Surjective (φ)) :
    U ⧸ ha.invertibleSupport ≃* V :=
  QuotientGroup.quotientKerEquivOfSurjective _ surj

/-- The support of the algebra centralizes the entire algebra object. -/
theorem support_le_centralizingUnits : ha.invertibleSupport ≤ centralizingUnits A := by
  intro x hx
  obtain ⟨e⟩ := (ha.mem_invertibleSupport_iff_free x).mp hx
  let : IsIso e.hom.f := (T).forget.map_isIso e.hom
  exact (isLocalModule_free_iff A (rep x)).mp
    (isLocalModule_of_mono e.hom (𝟙_ L).property)

/-- Free local module on a centralizing line. -/
def centralLine (A : C) [MonObj A] [IsCommMonObj A] (x : centralizingUnits A) : LocalModules A :=
  ⟨(rightModuleMonad A).free.obj (rep x.val), (isLocalModule_free_iff A _).mpr x.property⟩

/-- The tensorator descends to the local subcategory. -/
def centralLineMul (A : C) [MonObj A] [IsCommMonObj A] (x y : centralizingUnits A) :
    centralLine A (x*y) ≅ centralLine A x ⊗ centralLine A y :=
  (IsLocalModule A).isoMk ((rightModuleMonad A).free.mapIso (pair x.val y.val).symm ≪≫
    RightModules.freeTensoratorIso A _ _)

def centralInduction : centralizingUnits A →* (Skeleton L)ˣ := by
  let f : centralizingUnits A →* Skeleton L := {
    toFun := fun x => toSkeleton (centralLine A x)
    map_one' := by
      rw [Skeleton.one_eq]
      obtain ⟨e⟩ := (ha.mem_invertibleSupport_iff_free 1).mp ha.invertibleSupport.one_mem
      exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(IsLocalModule A).isoMk e⟩
    map_mul' := fun x y => (toSkeleton_eq_toSkeleton_iff.mpr
      ⟨centralLineMul A x y⟩).trans (Skeleton.toSkeleton_tensorObj _ _) }
  exact f.toHomUnits

@[simp] theorem centralInduction_val (x : centralizingUnits A) :
    (ha.centralInduction x).val = toSkeleton (centralLine A x) := rfl

theorem centralInduction_ker :
    ha.centralInduction.ker = ha.invertibleSupport.subgroupOf (centralizingUnits A) := by
  ext x
  change ha.centralInduction x = 1 ↔ x.val ∈ ha.invertibleSupport
  rw [Units.ext_iff, ha.centralInduction_val, Units.val_one, Skeleton.one_eq,
    toSkeleton_eq_toSkeleton_iff, ha.mem_invertibleSupport_iff_free]
  exact ⟨fun ⟨e⟩ => ⟨(IsLocalModule A).ι.mapIso e⟩,
    fun ⟨e⟩ => ⟨(IsLocalModule A).isoMk e⟩⟩

include ha in
/-- A local module is invertible precisely when the underlying
ordinary module is invertible. -/
theorem local_invertible_iff [IsAlgClosed k] (M : L) :
    IsTensorInvertible M ↔ IsTensorInvertible M.obj := by
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  exact isTensorInvertible_iff_map (IsLocalModule A).ι M

include ha in
theorem pointed_local_of_pointed_right [IsAlgClosed k] (p : IsPointedTensorCategory (C := RightModules A)) :
    IsPointedTensorCategory (C := L) := by
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  intro M sm
  exact (ha.local_invertible_iff M).mpr
    (p M.obj (FusionImage.simple k (IsLocalModule A).ι (IsLocalModule A).fullyFaithfulι M))

local notation "ψ" => Units.map (Skeleton.monoidHom (ObjectProperty.ι (IsLocalModule A)))

/-- The underlying module of a local induced line agrees with ordinary induction. -/
theorem forget_centralInduction (x : centralizingUnits A) :
    (ψ) (ha.centralInduction x) = (φ) x.val := by
  apply Units.ext
  exact toSkeleton_eq_toSkeleton_iff.mpr
    ⟨(IsLocalModule A).ι.mapIso (fromSkeletonToSkeletonIso (centralLine A x))⟩

/-- The image square on the groups of lines is a pullback. -/
theorem mem_range_centralInduction (y : (Skeleton L)ˣ) :
    y ∈ ha.centralInduction.range ↔ (ψ) y ∈ (φ).range := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,(ha.forget_centralInduction x).symm⟩
  · rintro ⟨x,hx⟩
    have eq : toSkeleton ((T).free.obj (rep x)) = toSkeleton (rep y).obj :=
      congrArg Units.val hx
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp eq
    let : IsIso e.hom.f := (T).forget.map_isIso e.hom
    have h := isLocalModule_of_mono e.hom (rep y).property
    let z : centralizingUnits A := ⟨x,(isLocalModule_free_iff A _).mp h⟩
    let f : centralLine A z ≅ rep y := (IsLocalModule A).isoMk e
    exact ⟨z,Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨f⟩).trans
      (toSkeleton_fromSkeleton_obj y.val))⟩

/-- A local line lifts from the ambient category exactly when its
carrier contains an invertible constituent. -/
theorem mem_range_centralInduction_iff (y : (Skeleton L)ˣ) :
    y ∈ ha.centralInduction.range ↔ ∃ x : U, ∃ j : rep x ⟶ (rep y).obj.A, j ≠ 0 := by
  rw [ha.mem_range_centralInduction,ha.mem_range_rightUnits]
  let e : rep ((ψ) y) ≅ (rep y).obj := fromSkeletonToSkeletonIso _
  let q := (T).forget.mapIso e
  apply exists_congr
  intro x
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j ≫ q.hom,fun z => hj ((cancel_mono q.hom).mp (z.trans Limits.zero_comp.symm))⟩
  · rintro ⟨j,hj⟩
    exact ⟨j ≫ q.inv,fun z => hj ((cancel_mono q.inv).mp (z.trans Limits.zero_comp.symm))⟩

theorem centralInduction_surjective (surj : Function.Surjective (φ)) :
    Function.Surjective ha.centralInduction :=
  fun y => (ha.mem_range_centralInduction y).mpr (surj _)

/-- The centralizing group modulo the support gives all local invertibles
as soon as all ordinary invertibles lift. -/
def localUnitsEquiv (surj : Function.Surjective (φ)) :
    (centralizingUnits A) ⧸ ha.invertibleSupport.subgroupOf (centralizingUnits A) ≃*
      (Skeleton L)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq ha.centralInduction_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (ha.centralInduction_surjective surj))

@[simp] theorem localUnitsEquiv_mk (surj : Function.Surjective (φ)) (x : centralizingUnits A) :
    ha.localUnitsEquiv surj (QuotientGroup.mk x) = ha.centralInduction x := rfl

end CatLib.IsConnectedEtaleAlgebraObject

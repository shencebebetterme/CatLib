/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:03:24 +08:00
-/
module

public import CatLib.FusionCategory.CondensableVacuum
public import CatLib.FusionCategory.Pointed.EtaleEmbedding
public import CatLib.GroupTheory.PrimeToCharacteristic
public import Mathlib.Order.GaloisConnection.Basic

/-! # The largest pointed connected étale subalgebra

In any characteristic the inclusion of the pointed part has an order
right adjoint on connected étale algebras. Restrict the invertible
support to the elements of order prime to the characteristic. This
does not require that a right adjoint preserve separability.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory PointedBraiding ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "S" => invertibles k C
local notation "P" => ClosedSimpleClasses.Category (S)
local notation "U" => (Skeleton C)ˣ

/-- There is a unique class of pointed étale algebras whose support
is the prime-to-characteristic part of the given invertible support. -/
theorem existsUnique_pointedCore (x : CondensableAlgebraClass k C) :
    ∃! a : CondensableAlgebraClass k P,
      (pointedSupport k C a).val = (support x).val ⊓ primeToCharSubgroup k U := by
  let := finiteUnits k C
  let H : (fusionForm k C).IsotropicSubgroups :=
    ⟨(support x).val ⊓ primeToCharSubgroup k U, (support x).property.mono inf_le_left⟩
  obtain ⟨a,ha⟩ := (mem_range_pointedSupport_iff H).mpr
    ((le_primeToCharSubgroup_iff _).mp inf_le_right)
  refine ⟨a,congrArg Subtype.val ha,fun b h => (pointedSupport k C).injective ?_⟩
  exact (Subtype.ext h : pointedSupport k C b = H).trans ha.symm

/-- The largest pointed connected étale subalgebra, as a class inside
the pointed subcategory. -/
def pointedCore (x : CondensableAlgebraClass k C) : CondensableAlgebraClass k P :=
  (existsUnique_pointedCore x).exists.choose

theorem pointedCore_support (x : CondensableAlgebraClass k C) :
    (pointedSupport k C (pointedCore x)).val =
      (support x).val ⊓ primeToCharSubgroup k U :=
  (existsUnique_pointedCore x).exists.choose_spec

/-- The entire invertible support is realized precisely when its order
is nonzero in the field. -/
theorem pointedCore_support_eq_iff (x : CondensableAlgebraClass k C) :
    pointedSupport k C (pointedCore x) = support x ↔ (Nat.card (support x).val : k) ≠ 0 := by
  let := finiteUnits k C
  rw [Subtype.ext_iff, pointedCore_support, primeToCharSubgroup_inf_eq]

/-- The order adjunction is valid in arbitrary characteristic. -/
theorem pointedCore_gc :
    GaloisConnection
      (mapEmbedding (k := k) (S).property.ι (S).property.fullyFaithfulι) pointedCore := by
  let := finiteUnits k C
  let := PointedFusionCategory.ofExisting k P (invertibles_pointed k C)
  intro a x
  rw [mapEmbedding_le_iff_support_le, ← (pointedSupport k C).le_iff_le]
  change (pointedSupport k C a).val ≤ (support x).val ↔
    (pointedSupport k C a).val ≤ (pointedSupport k C (pointedCore x)).val
  rw [pointedCore_support, le_inf_iff, and_iff_left]
  exact (le_primeToCharSubgroup_iff _).mpr
    ((mem_range_pointedSupport_iff _).mp ⟨a,rfl⟩)

def pointedCore_coinsertion :
    GaloisCoinsertion
      (mapEmbedding (k := k) (S).property.ι (S).property.fullyFaithfulι) pointedCore :=
  pointedCore_gc.toGaloisCoinsertion fun _ =>
    (mapEmbedding (S).property.ι (S).property.fullyFaithfulι).le_iff_le.mp (pointedCore_gc.l_u_le _)

theorem pointedCore_eq_pointedIsotropicEquiv [CharZero k] (x : CondensableAlgebraClass k C) :
    pointedCore x = pointedIsotropicEquiv k C (support x) := by
  let := finiteUnits k C
  apply (pointedSupport k C).injective
  exact ((pointedCore_support_eq_iff x).mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).trans
    ((pointedIsotropicEquiv k C).symm_apply_apply (support x)).symm

/-- The dimension of the core is the prime-to-characteristic part
of the order of the invertible support, with the convention p = 0
in characteristic zero. -/
theorem fpDim_pointedCore (p : ℕ) [CharP k p] (x : CondensableAlgebraClass k C) :
    fpDim (pointedCore x) = (ordCompl[p] (Nat.card (support x).val) : ℕ) := by
  let := finiteUnits k C
  rw [fpDim_pointedSupport, pointedCore_support, card_inf_primeToCharSubgroup k p]

/-- The ambient class of the largest pointed connected étale subalgebra. -/
def pointedPart (x : CondensableAlgebraClass k C) : CondensableAlgebraClass k C :=
  letI := SimpleClass.fintype k C
  mapEmbedding (S).property.ι (S).property.fullyFaithfulι (pointedCore x)

omit [Fintype (SimpleClass C)] in
theorem support_pointedPart (x : CondensableAlgebraClass k C) :
    (support (pointedPart x)).val = (support x).val ⊓ primeToCharSubgroup k U := by
  let := SimpleClass.fintype k C
  exact pointedCore_support x

omit [Fintype (SimpleClass C)] in
theorem fpDim_pointedPart (p : ℕ) [CharP k p] (x : CondensableAlgebraClass k C) :
    fpDim (pointedPart x) = (ordCompl[p] (Nat.card (support x).val) : ℕ) := by
  let := SimpleClass.fintype k C
  exact (fpDim_mapEmbedding (S).property.ι (S).property.fullyFaithfulι
    (pointedCore x)).trans (fpDim_pointedCore p x)

omit [Fintype (SimpleClass C)] in
theorem pointedPart_le (x : CondensableAlgebraClass k C) :
    pointedPart x ≤ x := by
  let := SimpleClass.fintype k C
  exact pointedCore_gc.l_u_le x

omit [Fintype (SimpleClass C)] in
theorem pointedPart_mono :
    Monotone (pointedPart (k := k) (C := C)) := by
  let := SimpleClass.fintype k C
  exact (mapEmbedding (S).property.ι (S).property.fullyFaithfulι).monotone.comp
    pointedCore_gc.monotone_u

omit [Fintype (SimpleClass C)] in
@[simp] theorem pointedPart_idem (x : CondensableAlgebraClass k C) :
    pointedPart (pointedPart x) = pointedPart x := by
  let := SimpleClass.fintype k C
  exact pointedCore_gc.l_u_l_eq_l (pointedCore x)

omit [Fintype (SimpleClass C)] in
theorem pointedPart_of_eq_self_iff {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    pointedPart (of a) = of a ↔ pointedSubcategory A := by
  let := SimpleClass.fintype k C
  rw [← pointed_range_iff a]
  refine ⟨fun h => ⟨pointedCore (of a),h⟩,?_⟩
  rintro ⟨y,hy⟩
  rw [← hy]
  exact pointedCore_gc.l_u_l_eq_l y

omit [Fintype (SimpleClass C)] in
theorem pointedPart_eq_self_iff (x : CondensableAlgebraClass k C) :
    pointedPart x = x ↔ fpDim x = Nat.card (support x).val := by
  refine Quotient.inductionOn x ?_
  intro A
  have a : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  exact (pointedPart_of_eq_self_iff a).trans
    (a.card_invertibleSupport_eq_iff.symm.trans eq_comm)

omit [Fintype (SimpleClass C)] in
/-- The ambient invertible support is complete on the fixed points. -/
theorem eq_iff_support_eq_of_pointed {x y : CondensableAlgebraClass k C}
    (hx : pointedPart x = x) (hy : pointedPart y = y) :
    x = y ↔ (support x).val = (support y).val := by
  let := SimpleClass.fintype k C
  refine ⟨fun eq => by rw [eq],fun eq => ?_⟩
  have h : pointedCore x = pointedCore y := by
    apply (pointedSupport k C).injective
    apply Subtype.ext
    rw [pointedCore_support, pointedCore_support, eq]
  exact hx.symm.trans ((congrArg
    (mapEmbedding (S).property.ι (S).property.fullyFaithfulι) h).trans hy)

omit [Fintype (SimpleClass C)] in
theorem le_pointedPart_iff {x y : CondensableAlgebraClass k C} (h : pointedPart x = x) :
    x ≤ pointedPart y ↔ x ≤ y :=
  ⟨fun le => le.trans (pointedPart_le y), fun le => h ▸ pointedPart_mono le⟩

omit [Fintype (SimpleClass C)] in
/-- The ambient pointed part is the greatest pointed subobject. -/
theorem isGreatest_pointedPart (x : CondensableAlgebraClass k C) :
    IsGreatest {z | pointedPart z = z ∧ z ≤ x} (pointedPart x) :=
  ⟨⟨pointedPart_idem x,pointedPart_le x⟩,fun _ hz => (le_pointedPart_iff hz.1).mpr hz.2⟩

omit [Fintype (SimpleClass C)] in
theorem pointedPart_eq_bot_iff (p : ℕ) [CharP k p] (x : CondensableAlgebraClass k C) :
    pointedPart x = ⊥ ↔ ordCompl[p] (Nat.card (support x).val) = 1 := by
  have h : pointedPart x = ⊥ ↔ fpDim (pointedPart x) = fpDim (⊥ : CondensableAlgebraClass k C) :=
    ⟨congrArg fpDim, fun eq => by
      by_contra ne
      exact (strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)).ne eq.symm⟩
  rw [h, fpDim_pointedPart p, fpDim_bot, Nat.cast_eq_one]

omit [Fintype (SimpleClass C)] in
/-- Taking the largest pointed connected étale subalgebra commutes
with every fully faithful linear braided tensor functor. -/
theorem pointedPart_mapEmbedding {D : Type*} [Category* D] [FusionCategory k D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (x : CondensableAlgebraClass k C) :
    pointedPart (mapEmbedding F ff x) = mapEmbedding F ff (pointedPart x) := by
  have h : pointedPart (mapEmbedding F ff (pointedPart x)) = mapEmbedding F ff (pointedPart x) := by
    rw [pointedPart_eq_self_iff, fpDim_mapEmbedding, card_support_mapEmbedding]
    exact (pointedPart_eq_self_iff _).mp (pointedPart_idem x)
  have le : mapEmbedding F ff (pointedPart x) ≤ pointedPart (mapEmbedding F ff x) :=
    (le_pointedPart_iff h).mpr ((mapEmbedding F ff).monotone (pointedPart_le x))
  symm
  refine le.eq_or_lt.resolve_right fun lt => (strictMono_fpDim lt).ne ?_
  rw [fpDim_mapEmbedding, fpDim_pointedPart (ringChar k),
    fpDim_pointedPart (ringChar k), card_support_mapEmbedding]

end CatLib.CondensableAlgebraClass

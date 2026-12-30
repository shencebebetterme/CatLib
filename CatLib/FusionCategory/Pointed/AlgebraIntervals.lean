/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:28:05 +08:00
-/
module

public import CatLib.FusionCategory.EtaleIntervals
public import CatLib.FusionCategory.Pointed.EtaleAction

/-! # The interval of pointed connected étale subalgebras

For a fixed connected étale algebra the pointed subalgebras coincide
with the entire lower interval at its pointed part. The support map
identifies this interval with the subgroup lattice of the invertible
support of the pointed part, in every characteristic. Each subgroup is
realized inside the given algebra and its order computes the dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory PointedBraiding ClosedSimpleClasses
open scoped CategoryTheory.Obj
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]
local notation "U" => (Skeleton C)ˣ

theorem pointedPart_eq_of_le {x y : CondensableAlgebraClass k C}
    (le : x ≤ y) (hy : pointedPart y = y) : pointedPart x = x := by
  let := SimpleClass.fintype k C
  let S := invertibles k C
  obtain ⟨a,ha⟩ := isLowerSet_range_mapEmbedding S.property.ι S.property.fullyFaithfulι
    le ⟨pointedCore y,hy⟩
  rw [← ha]
  exact pointedCore_gc.l_u_l_eq_l a

/-- The ideal of all algebras beneath the pointed part is exactly
the ideal of pointed algebras beneath the original class. -/
theorem le_pointedPart_iff_le_and_pointed (x y : CondensableAlgebraClass k C) :
    x ≤ pointedPart y ↔ x ≤ y ∧ pointedPart x = x :=
  ⟨fun le => ⟨le.trans (pointedPart_le y),pointedPart_eq_of_le le (pointedPart_idem y)⟩,
    fun h => (le_pointedPart_iff h.2).mpr h.1⟩

theorem le_iff_support_of_pointed {x : CondensableAlgebraClass k C}
    (hx : pointedPart x = x) (y : CondensableAlgebraClass k C) :
    x ≤ y ↔ support x ≤ support y := by
  let := SimpleClass.fintype k C
  let S := invertibles k C
  let := PointedFusionCategory.ofExisting k S.Category (invertibles_pointed k C)
  rw [← hx]
  exact mapEmbedding_le_iff_support_le S.property.ι S.property.fullyFaithfulι (pointedCore x) y

/-- Ambient subgroup version, with no dependence on a choice of
identification of the invertible support. -/
def pointedSupportIic (x : CondensableAlgebraClass k C) :
    Set.Iic (pointedPart x) ≃o Set.Iic (support (pointedPart x)).val := by
  let := finiteUnits k C
  let := SimpleClass.fintype k C
  let S := invertibles k C
  let := PointedFusionCategory.ofExisting k S.Category (invertibles_pointed k C)
  let f (y : Set.Iic (pointedPart x)) : Set.Iic (support (pointedPart x)).val :=
    ⟨(support y.val).val, support_mono y.property⟩
  have le (a b : Set.Iic (pointedPart x)) : f a ≤ f b ↔ a ≤ b :=
    (le_iff_support_of_pointed (pointedPart_eq_of_le a.property (pointedPart_idem x)) b.val).symm
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f le) ?_
  rintro ⟨H,h⟩
  let K : (fusionForm k C).IsotropicSubgroups := ⟨H,(support (pointedPart x)).property.mono h⟩
  have prime : H ≤ primeToCharSubgroup k U := by
    exact h.trans (by rw [support_pointedPart]; exact inf_le_right)
  obtain ⟨a,ha⟩ := (mem_range_pointedSupport_iff K).mpr ((le_primeToCharSubgroup_iff H).mp prime)
  let E := mapEmbedding (k := k) S.property.ι S.property.fullyFaithfulι
  have sub : E a ≤ pointedPart x := by
    apply (mapEmbedding_le_iff_support_le S.property.ι S.property.fullyFaithfulι a _).mpr
    change pointedSupport k C a ≤ support (pointedPart x)
    rw [ha]
    exact h
  have hval : (support (E a)).val = H := congrArg Subtype.val ha
  exact ⟨⟨E a,sub⟩,Subtype.ext hval⟩

@[simp] theorem pointedSupportIic_val (x : CondensableAlgebraClass k C)
    (y : Set.Iic (pointedPart x)) :
    (pointedSupportIic x y).val = (support y.val).val := rfl

/-- The subgroup lattice description with any specified support
identity. Useful for kernels identified by an external construction. -/
def pointedIntervalOfEq (x : CondensableAlgebraClass k C) {H : Subgroup U}
    (eq : (support (pointedPart x)).val = H) :
    Set.Iic (pointedPart x) ≃o Subgroup H :=
  ((pointedSupportIic x).trans (Set.orderIsoOfEq _ _ (congrArg Set.Iic eq))).trans
    (Subgroup.MapSubtype.orderIso H).symm

/-- The pointed interval is the full subgroup lattice of the largest
pointed support. -/
abbrev pointedInterval (x : CondensableAlgebraClass k C) :
    Set.Iic (pointedPart x) ≃o Subgroup (support (pointedPart x)).val :=
  pointedIntervalOfEq x rfl

variable (x : CondensableAlgebraClass k C) {H : Subgroup (Skeleton C)ˣ}
    (eq : (support (pointedPart x)).val = H)

/-- Returning a subgroup to the ambient group recovers the exact support. -/
@[simp] theorem pointedIntervalOfEq_map (y : Set.Iic (pointedPart x)) :
    (pointedIntervalOfEq x eq y).map H.subtype = (support y.val).val := by
  have hy : (support y.val).val ≤ H := eq ▸ support_mono y.property
  exact Subgroup.map_subgroupOf_eq_of_le hy

theorem fpDim_pointedIntervalOfEq (y : Set.Iic (pointedPart x)) :
    fpDim y.val = Nat.card (pointedIntervalOfEq x eq y) := by
  have h := (pointedPart_eq_self_iff _).mp (pointedPart_eq_of_le y.property (pointedPart_idem x))
  rw [← pointedIntervalOfEq_map x eq y, Subgroup.card_map_of_injective H.subtype_injective] at h
  exact h

@[simp] theorem fpDim_pointedIntervalOfEq_symm (K : Subgroup H) :
    fpDim ((pointedIntervalOfEq x eq).symm K).val = Nat.card K := by
  rw [fpDim_pointedIntervalOfEq x eq, OrderIso.apply_symm_apply]

end CatLib.CondensableAlgebraClass

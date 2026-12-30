/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:36:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReflectInvertible
public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.EtaleSubcategory
public import CatLib.FusionCategory.Pointed.EtaleClassification
public import CatLib.FusionCategory.Pointed.InvertibleForm
public import CatLib.GroupTheory.PreMetricInterval

/-! # Étale algebras in the pointed part of a braided fusion category

The inclusion of the pointed subcategory identifies the groups of
invertible objects and their quadratic forms. It embeds the poset of
isotropic subgroups in the poset of connected étale algebra classes.
The image is characterized either by support on invertible simples
or by equality in the dimension bound for the invertible support.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding ClosedSimpleClasses
open scoped CategoryTheory.Obj
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

/-- Inclusion of the pointed subcategory preserves all invertible objects. -/
def ClosedSimpleClasses.invertibleUnitsEquiv (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] :
    (Skeleton (invertibles k C).Category)ˣ ≃* (Skeleton C)ˣ := by
  let S := invertibles k C
  let : Simple (𝟙_ S.Category) := FusionCategory.simpleUnit k
  let := finiteUnits k C
  let := finiteUnits k S.Category
  let := Fintype.ofFinite (Skeleton S.Category)ˣ
  let := Fintype.ofFinite (Skeleton C)ˣ
  let e := ((simpleClassEquivTensorUnits (invertibles_pointed k C)).symm.trans
    S.simpleEquiv).trans (invertibleLabelsEquiv k)
  exact MulEquiv.ofBijective (Units.map (Skeleton.monoidHom S.property.ι))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨injective_map_units S.property.ι S.property.fullyFaithfulι, Fintype.card_congr e⟩)

variable [BraidedCategory C] [BraidedCategory D]

omit [IsAlgClosed k] in
/-- Pullback along a fully faithful braided functor recovers the original support. -/
theorem IsConnectedEtaleAlgebraObject.invertibleSupport_map_comap
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    (a.map F ff).invertibleSupport.comap (Units.map (Skeleton.monoidHom F)) =
      a.invertibleSupport := by
  ext x
  have e : F.obj (rep x) ≅ rep (Units.map (Skeleton.monoidHom F) x) :=
    (fromSkeletonToSkeletonIso _).symm
  rw [Subgroup.mem_comap, (a.map F ff).mem_invertibleSupport_of_iso e, a.mem_invertibleSupport]
  let := ff.faithful
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨f,rfl⟩ := (ff.map_bijective _ _).surjective j
    exact ⟨f, fun z => hj (by rw [z,F.map_zero])⟩
  · rintro ⟨j,hj⟩
    exact ⟨F.map j, fun z => hj (F.map_eq_zero_iff.mp z)⟩

namespace CondensableAlgebraClass

variable (k C)

variable {k C}

omit [IsAlgClosed k] in
theorem support_mapEmbedding_comap (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (x : CondensableAlgebraClass k C) :
    (support (mapEmbedding F ff x)).val.comap (Units.map (Skeleton.monoidHom F)) =
      (support x).val := by
  refine Quotient.inductionOn x ?_
  intro A
  exact IsConnectedEtaleAlgebraObject.invertibleSupport_map_comap F ff
    (show IsConnectedEtaleAlgebraObject k A.obj.X from A.property)

omit [IsAlgClosed k] in
/-- Every invertible summand of the image comes from an invertible
summand of the source. No surjectivity on ambient invertible groups
is required. -/
theorem support_mapEmbedding (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (x : CondensableAlgebraClass k C) :
    (support (mapEmbedding F ff x)).val =
      (support x).val.map (Units.map (Skeleton.monoidHom F)) := by
  let := ff.full
  let := ff.faithful
  rw [← support_mapEmbedding_comap F ff x]
  symm
  apply Subgroup.map_comap_eq_self
  refine Quotient.inductionOn x ?_
  intro A y hy
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let := (invertible y).simple
  have a : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  obtain ⟨i,hi⟩ := ((a.map F ff).mem_invertibleSupport y).mp hy
  exact (mem_map_units_range_iff F y).mpr (FusionImage.constituent k F ff i hi)

omit [IsAlgClosed k] in
@[simp] theorem card_support_mapEmbedding (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (x : CondensableAlgebraClass k C) :
    Nat.card (support (mapEmbedding F ff x)).val = Nat.card (support x).val := by
  rw [support_mapEmbedding, Subgroup.card_map_of_injective (injective_map_units F ff)]

section PointedPart
variable [Fintype (SimpleClass C)]
local notation "S" => invertibles k C
local notation "P" => ClosedSimpleClasses.Category (S)
variable (k C)

/-- The support of a pointed algebra, viewed in the ambient group of invertibles. -/
def pointedSupport :
    letI := finiteUnits k C
    CondensableAlgebraClass k P ↪o (fusionForm k C).IsotropicSubgroups := by
  let := PointedFusionCategory.ofExisting k P (invertibles_pointed k C)
  let := finiteUnits k P
  let := finiteUnits k C
  let E := mapEmbedding (k := k) (S).property.ι (S).property.fullyFaithfulι
  have le (x y : CondensableAlgebraClass k P) : support (E x) ≤ support (E y) ↔ x ≤ y := by
    refine ⟨fun h => (le_iff_support_le x y).mpr ?_, fun h => support_mono (E.monotone h)⟩
    change (support x).val ≤ (support y).val
    rw [← support_mapEmbedding_comap (S).property.ι (S).property.fullyFaithfulι x,
      ← support_mapEmbedding_comap (S).property.ι (S).property.fullyFaithfulι y]
    exact Subgroup.comap_mono h
  exact ⟨⟨fun x => support (E x), fun _ _ e =>
    le_antisymm ((le _ _).mp e.le) ((le _ _).mp e.ge)⟩, le _ _⟩

variable {k C}

theorem pointedSupport_eq_iff (x : CondensableAlgebraClass k P)
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups) :
    pointedSupport k C x = H ↔
      (support x).val = H.val.comap (invertibleUnitsEquiv k C).toMonoidHom := by
  let := finiteUnits k C
  have eq : (pointedSupport k C x).val.comap (invertibleUnitsEquiv k C).toMonoidHom =
      (support x).val := support_mapEmbedding_comap (S).property.ι (S).property.fullyFaithfulι x
  rw [← eq, (Subgroup.comap_injective (f := (invertibleUnitsEquiv k C).toMonoidHom)
    (invertibleUnitsEquiv k C).surjective).eq_iff, Subtype.ext_iff]

theorem mem_range_pointedSupport_iff
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups) :
    H ∈ Set.range (pointedSupport k C) ↔ (Nat.card H.val : k) ≠ 0 := by
  let := PointedFusionCategory.ofExisting k P (invertibles_pointed k C)
  let := finiteUnits k P
  let := finiteUnits k C
  let e := invertibleUnitsEquiv k C
  let j := (fusionForm k P).isotropicCongr (fusionForm k C) e (raw_map (k := k) (S).property.ι)
  have card : Nat.card (j.symm H).val = Nat.card H.val :=
    Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun _ => Iff.rfl))
  rw [← card, ← mem_range_support_iff (j.symm H)]
  exact exists_congr fun x => (pointedSupport_eq_iff x H).trans
    (show (support x).val = (j.symm H).val ↔ support x = j.symm H from Subtype.ext_iff.symm)

/-- Realizability of every isotropic subgroup is equivalent to
invertibility of the order of the ambient group of invertibles. -/
theorem pointedSupport_surjective_iff :
    Function.Surjective (pointedSupport k C) ↔ (Nat.card (Skeleton C)ˣ : k) ≠ 0 := by
  let := finiteUnits k C
  rw [(fusionForm k C).card_ne_zero_iff_isotropic]
  exact forall_congr' fun H => mem_range_pointedSupport_iff H

/-- A class lies in the image of pointed inclusion if and only if
its carrier is supported on the invertible simples. -/
theorem pointed_range_iff {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    of a ∈ Set.range (mapEmbedding (S).property.ι (S).property.fullyFaithfulι) ↔
      pointedSubcategory A := by
  rw [mapEmbedding_range_iff, ← invertibles_property k C]
  exact ⟨fun h => (S).property.prop_of_iso h.getIso h.witness.property,
    fun h => ⟨⟨A,h⟩,⟨Iso.refl _⟩⟩⟩

theorem pointed_class_eq_iff (x : CondensableAlgebraClass k P)
    {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    mapEmbedding (S).property.ι (S).property.fullyFaithfulι x = of a ↔
      pointedSubcategory A ∧ support (of a) = pointedSupport k C x := by
  let := finiteUnits k C
  refine ⟨fun h => ⟨(pointed_range_iff a).mp ⟨x,h⟩,congrArg support h.symm⟩,?_⟩
  rintro ⟨p,e⟩
  obtain ⟨y,hy⟩ := (pointed_range_iff a).mpr p
  rw [← hy] at e ⊢
  exact congrArg _ ((pointedSupport k C).injective e.symm)

/-- The ambient support computes the dimension in the pointed part. -/
theorem fpDim_pointedSupport (x : CondensableAlgebraClass k P) :
    fpDim x = Nat.card (pointedSupport k C x).val := by
  refine Quotient.inductionOn x ?_
  intro A
  have a : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  let b := a.map (S).property.ι (S).property.fullyFaithfulι
  exact (fpDim_mapEmbedding (S).property.ι (S).property.fullyFaithfulι (of a)).symm.trans
    (b.fpDim_of_pointed ((pointed_range_iff b).mp ⟨of a,rfl⟩))

end PointedPart

variable (k C) [CharZero k]

/-- The isotropic subgroup correspondence on the intrinsic pointed part,
transported to the invertible group of the ambient category. -/
def pointedIsotropicEquiv [Fintype (SimpleClass C)] :
    letI := finiteUnits k C
    (fusionForm k C).IsotropicSubgroups ≃o
      CondensableAlgebraClass k (invertibles k C).Category := by
  let := finiteUnits k C
  exact (OrderIso.ofSurjective (pointedSupport k C)
    (pointedSupport_surjective_iff.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))).symm

/-- Realize an isotropic subgroup by a connected étale algebra supported
on invertible objects in the ambient category. -/
def ofIsotropic :
    letI := finiteUnits k C
    (fusionForm k C).IsotropicSubgroups ↪o CondensableAlgebraClass k C := by
  let := SimpleClass.fintype k C
  let := finiteUnits k C
  let S := invertibles k C
  exact (pointedIsotropicEquiv k C).toOrderEmbedding.trans
    (mapEmbedding S.property.ι S.property.fullyFaithfulι)

variable {k C}

@[simp] theorem support_ofIsotropic
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups) :
    support (ofIsotropic k C H) = H := by
  let := SimpleClass.fintype k C
  let := finiteUnits k C
  exact (pointedIsotropicEquiv k C).symm_apply_apply H

theorem ofIsotropic_eq_of_iff
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups)
    {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    ofIsotropic k C H = of a ↔ pointedSubcategory A ∧ a.invertibleSupport = H.val := by
  let := SimpleClass.fintype k C
  let := finiteUnits k C
  have eq : pointedSupport k C (pointedIsotropicEquiv k C H) = H :=
    (pointedIsotropicEquiv k C).symm_apply_apply H
  exact (pointed_class_eq_iff (pointedIsotropicEquiv k C H) a).trans (by
    rw [eq, Subtype.ext_iff, support_of])

@[simp] theorem fpDim_ofIsotropic
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups) :
    fpDim (ofIsotropic k C H) = Nat.card H.val := by
  let := SimpleClass.fintype k C
  let := finiteUnits k C
  let S := invertibles k C
  let x := pointedIsotropicEquiv k C H
  have eq : pointedSupport k C x = H := (pointedIsotropicEquiv k C).symm_apply_apply H
  exact (fpDim_mapEmbedding S.property.ι S.property.fullyFaithfulι x).trans
    ((fpDim_pointedSupport x).trans (by rw [eq]))

/-- If all connected étale algebras are supported on invertible simples,
the realization of isotropic subgroups is an order isomorphism. -/
def isotropicOrderIso
    (h : ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A → pointedSubcategory A) :
    letI := finiteUnits k C
    (fusionForm k C).IsotropicSubgroups ≃o CondensableAlgebraClass k C := by
  let := finiteUnits k C
  exact OrderIso.ofSurjective (ofIsotropic k C) fun x => by
    refine Quotient.inductionOn x ?_
    intro A
    have a : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    exact ⟨support (of a), (ofIsotropic_eq_of_iff _ a).mpr ⟨h _ a,rfl⟩⟩

end CondensableAlgebraClass
end CatLib

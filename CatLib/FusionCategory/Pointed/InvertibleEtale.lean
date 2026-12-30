/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:36:24 +08:00
-/
module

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

variable (k C) [CharZero k]

/-- The isotropic subgroup correspondence on the intrinsic pointed part,
transported to the invertible group of the ambient category. -/
def pointedIsotropicEquiv [Fintype (SimpleClass C)] :
    letI := finiteUnits k C
    (fusionForm k C).IsotropicSubgroups ≃o
      CondensableAlgebraClass k (invertibles k C).Category := by
  let S := invertibles k C
  let := PointedFusionCategory.ofExisting k S.Category (invertibles_pointed k C)
  let := finiteUnits k C
  let := finiteUnits k S.Category
  let e := invertibleUnitsEquiv k C
  let j := (fusionForm k S.Category).isotropicCongr (fusionForm k C) e
    (raw_map (k := k) S.property.ι)
  exact j.symm.trans supportOrderIso.symm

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

omit [CharZero k] in
theorem support_mapEmbedding_comap (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (x : CondensableAlgebraClass k C) :
    (support (mapEmbedding F ff x)).val.comap (Units.map (Skeleton.monoidHom F)) =
      (support x).val := by
  refine Quotient.inductionOn x ?_
  intro A
  exact IsConnectedEtaleAlgebraObject.invertibleSupport_map_comap F ff
    (show IsConnectedEtaleAlgebraObject k A.obj.X from A.property)

@[simp] theorem support_ofIsotropic
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups) :
    support (ofIsotropic k C H) = H := by
  let := SimpleClass.fintype k C
  let S := invertibles k C
  let := PointedFusionCategory.ofExisting k S.Category (invertibles_pointed k C)
  let := finiteUnits k S.Category
  let := finiteUnits k C
  let e := invertibleUnitsEquiv k C
  let j := (fusionForm k S.Category).isotropicCongr (fusionForm k C) e
    (raw_map (k := k) S.property.ι)
  apply Subtype.ext
  apply Subgroup.comap_injective (f := e.toMonoidHom) e.surjective
  exact (support_mapEmbedding_comap S.property.ι S.property.fullyFaithfulι
    (pointedIsotropicEquiv k C H)).trans (congrArg Subtype.val
      (supportOrderIso.apply_symm_apply (j.symm H)))

theorem ofIsotropic_eq_of_iff
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups)
    {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    ofIsotropic k C H = of a ↔ pointedSubcategory A ∧ a.invertibleSupport = H.val := by
  let := SimpleClass.fintype k C
  let S := invertibles k C
  let e := pointedIsotropicEquiv k C
  rw [← invertibles_property k C]
  constructor
  · intro h
    refine ⟨?_,congrArg Subtype.val ((congrArg support h.symm).trans (support_ofIsotropic H))⟩
    have claim (x : CondensableAlgebraClass k S.Category) :
        mapEmbedding S.property.ι S.property.fullyFaithfulι x = of a → S.property A := by
      refine Quotient.inductionOn x ?_
      intro B eq
      have b : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
      obtain ⟨i⟩ := (of_eq_of_iff (b.map S.property.ι S.property.fullyFaithfulι) a).mp eq
      exact S.property.prop_of_iso ((Mon.forget C).mapIso i) B.obj.X.property
    exact claim (e H) h
  · rintro ⟨p,h⟩
    let := restrictMonObj S.property p
    let b := S.restrictEtale a p
    let K := e.symm (of b)
    have eq : ofIsotropic k C K = of a := by
      change mapEmbedding S.property.ι S.property.fullyFaithfulι (e (e.symm (of b))) = _
      rw [e.apply_symm_apply]
      exact (of_eq_of_iff _ a).mpr ⟨restrictMonObjIso S.property p⟩
    have kh : K = H := (support_ofIsotropic K).symm.trans
      ((congrArg support eq).trans (Subtype.ext h))
    exact kh ▸ eq

@[simp] theorem fpDim_ofIsotropic
    (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups) :
    fpDim (ofIsotropic k C H) = Nat.card H.val := by
  have claim (x : CondensableAlgebraClass k C) :
      ofIsotropic k C H = x → fpDim x = Nat.card H.val := by
    refine Quotient.inductionOn x ?_
    intro A eq
    have a : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    obtain ⟨p,h⟩ := (ofIsotropic_eq_of_iff H a).mp eq
    exact (a.fpDim_of_pointed p).trans (by rw [h])
  exact claim _ rfl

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

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:51:10 +08:00
-/
module

public import CatLib.FusionCategory.CondensableAdjunction
public import CatLib.FusionCategory.Pointed.InvertibleEtale

/-! # The largest pointed subalgebra of a connected étale algebra

A braided functor pulls back the support of an algebra by its right
adjoint. In particular restriction to the pointed part retains every
invertible summand and realizes the isotropic subgroup given by the
support. The resulting subalgebra is universal among the connected
étale subalgebras supported on invertible simples.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory PointedBraiding ClosedSimpleClasses
open scoped CategoryTheory.Obj
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

section Adjunction

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [FusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]

theorem IsConnectedEtaleAlgebraObject.invertibleSupport_rightAdjoint
    {A : D} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) :
    (h.rightAdjoint a).invertibleSupport =
      h.invertibleSupport.comap (Units.map (Skeleton.monoidHom F)) := by
  ext x
  let e : F.obj (rep x) ≅ rep (Units.map (Skeleton.monoidHom F) x) :=
    (fromSkeletonToSkeletonIso _).symm
  let i := LinearAdjunction.homEquiv k a (rep x) A
  rw [(h.rightAdjoint a).mem_invertibleSupport, Subgroup.mem_comap,
    h.mem_invertibleSupport_of_iso e]
  exact ⟨fun ⟨f,n⟩ => ⟨i f,i.map_ne_zero_iff.mpr n⟩,
    fun ⟨f,n⟩ => ⟨i.symm f,i.symm.map_ne_zero_iff.mpr n⟩⟩

namespace CondensableAlgebraClass

theorem support_rightAdjoint (x : CondensableAlgebraClass k D) :
    (support (rightAdjoint a x)).val =
      (support x).val.comap (Units.map (Skeleton.monoidHom F)) := by
  refine Quotient.inductionOn x ?_
  intro A
  exact IsConnectedEtaleAlgebraObject.invertibleSupport_rightAdjoint a
    (show IsConnectedEtaleAlgebraObject k A.obj.X from A.property)

end CondensableAlgebraClass
end Adjunction

namespace CondensableAlgebraClass
variable {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]

/-- The order embedding of isotropic subgroups is left adjoint to
taking the invertible support. -/
theorem ofIsotropic_gc :
    GaloisConnection (ofIsotropic k C) support := by
  let := SimpleClass.fintype k C
  let S := invertibles k C
  let := SimpleClass.fintype k S.Category
  let F := S.property.ι
  let ff := S.property.fullyFaithfulι
  obtain ⟨R,⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  let := a.rightAdjointLaxMonoidal
  let e := pointedIsotropicEquiv k C
  intro H x
  have r : e (support x) = rightAdjoint a x := by
    let q := invertibleUnitsEquiv k C
    apply e.symm.injective
    rw [e.symm_apply_apply]
    rw [← support_ofIsotropic (e.symm (rightAdjoint a x))]
    apply Subtype.ext
    apply Subgroup.comap_injective (f := q.toMonoidHom) q.surjective
    refine (support_rightAdjoint a x).symm.trans ?_
    change (support (rightAdjoint a x)).val =
      (support (mapEmbedding F ff (e (e.symm (rightAdjoint a x))))).val.comap
        (Units.map (Skeleton.monoidHom F))
    rw [e.apply_symm_apply]
    exact (support_mapEmbedding_comap F ff (rightAdjoint a x)).symm
  change mapEmbedding F ff (e H) ≤ x ↔ _
  rw [mapEmbedding_gc a ff, ← r, e.le_iff_le]

/-- Taking support is a retraction of the isotropic subgroup realization. -/
def ofIsotropic_coinsertion : GaloisCoinsertion (ofIsotropic k C) support :=
  ofIsotropic_gc.toGaloisCoinsertion fun H => (support_ofIsotropic H).le

/-- The subgroup algebra embeds in a connected étale algebra precisely
when all of its invertible summands occur. -/
theorem ofIsotropic_le_of_iff (H : letI := finiteUnits k C; (fusionForm k C).IsotropicSubgroups)
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) :
    ofIsotropic k C H ≤ of h ↔ H.val ≤ h.invertibleSupport :=
  ofIsotropic_gc H (of h)

end CondensableAlgebraClass
end CatLib

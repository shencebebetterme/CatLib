/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:51:10 +08:00
-/
module

public import CatLib.FusionCategory.CondensableAdjunction
public import CatLib.FusionCategory.Pointed.PointedCore
public import CatLib.FusionCategory.Pointed.InducedSupport

/-! # The largest pointed subalgebra of a connected étale algebra

In characteristic zero a braided functor pulls back the support of an
algebra by its right adjoint. In particular restriction to the pointed part retains every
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
  rw [(h.rightAdjoint a).mem_invertibleSupport_rightAdjoint_iff a (Y := A) (Iso.refl _),
    Subgroup.mem_comap,h.mem_invertibleSupport_of_iso e]
  exact nontrivial_iff_exists_ne 0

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
  let e := pointedIsotropicEquiv k C
  intro H x
  change mapEmbedding S.property.ι S.property.fullyFaithfulι (e H) ≤ x ↔ _
  rw [pointedCore_gc, pointedCore_eq_pointedIsotropicEquiv]
  exact e.le_iff_le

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

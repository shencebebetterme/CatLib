/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:07:48 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeDominance
public import CatLib.FusionCategory.Center.Fusion

/-!
# Semisimplicity and density for relative centers

For a tensor subcategory of a fusion category over an algebraically
closed field of characteristic zero, restriction from the Drinfeld
center is dominant. Its source is fusion. Preservation of projectives
makes the relative unit projective, so dominance gives actual retracts.

See Gelaki–Naidu–Nikshych, *Centers of graded fusion categories*,
Remark 2.2 and §3.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits

set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k]

/-- A dominant tensor functor from a fusion category to a finite
tensor category makes its target fusion. -/
theorem IsDominant.isFusionCategory [IsAlgClosed k] {A B : Type*} [Category* A]
    [Category* B] [FusionCategory k A] [FiniteTensorCategory k B]
    (F : A ⥤ B) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (dom : IsDominant F) :
    IsFusionCategory k B := by
  let := (IsTensorFunctor.toQuasiTensorStructure k F).preservesProjectives_of_dominant k dom
  let := FusionCategory.projective k (𝟙_ A)
  have p := Projective.of_iso (Functor.Monoidal.εIso F).symm (F.projective_obj (𝟙_ A))
  exact { semisimple := (projective_unit_iff_semisimple k).mp p }

/-- In a fusion category, every subquotient is a retract. -/
theorem IsDominant.exists_retract {A B : Type*} [Category* A] [Category* B]
    [FusionCategory k B] {F : A ⥤ B} (dom : IsDominant F) (Y : B) :
    ∃ X, Nonempty (Retract Y (F.obj X)) := by
  obtain ⟨X,S,i,p,hi,hp⟩ := dom Y
  let := FusionCategory.projective k Y
  let := FusionCategory.projective k S
  let := injective_of_projective S
  let r : Retract Y S := ⟨Projective.factorThru (𝟙 _) p,p,Projective.factorThru_comp ..⟩
  exact ⟨X,⟨r.trans ⟨i,Injective.factorThru (𝟙 _) i,Injective.comp_factorThru ..⟩⟩⟩

namespace RelativeCenter

attribute [local instance] FusionCenter.centerRigid FusionCategory.center
variable [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]
    {P : ObjectProperty C} [P.IsMonoidal] (h : IsTensorSubcategory P)

/-- A relative center is fusion as soon as the forgetful functor has
a right adjoint and restriction is dominant. -/
@[instance_reducible] def fusionOfDominant {D : Type*} [Category* D] [MonoidalCategory D]
    [RigidCategory D] (F : D ⥤ C) [F.Monoidal] {I : C ⥤ RelativeCenter F}
    (a : forget F ⊣ I) (dom : IsDominant (restrict F)) : FusionCategory k (RelativeCenter F) := by
  let := finiteTensorOfAdjunction k F a
  let := restrict_isTensorFunctor k F
  let := IsDominant.isFusionCategory k (restrict F) dom
  exact FusionCategory.ofExisting k _

/-- The relative center of a fusion category over any tensor subcategory
is fusion with its original tensor product. -/
@[instance_reducible] def fusion : FusionCategory k (RelativeCenter P.ι) := by
  letI : RigidCategory P.FullSubcategory := (h.finiteTensorCategory k).rigid
  exact fusionOfDominant k P.ι (RelativeEnd.finiteAdjunction k h).2
    (RelativeEnd.dominant_restrict k h)

include k h in
/-- Every relative central object is a retract of the restriction
of an ordinary central object. -/
theorem exists_restrict_retract (Y : RelativeCenter P.ι) :
    ∃ X : Center C, Nonempty (Retract Y ((restrict P.ι).obj X)) := by
  let := fusion k h
  exact IsDominant.exists_retract k (RelativeEnd.dominant_restrict k h) Y

end RelativeCenter
end CatLib

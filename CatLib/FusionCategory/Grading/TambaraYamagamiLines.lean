/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:40:51 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiImage

/-! # Invertible images under dominant tensor functors

If a noninvertible simple of a generalized Tambara–Yamagami category
contributes to the target unit, every target simple is the image of a
line. The unit lifting argument below is extracted from the proof of
`HasTambaraYamagamiRules.unit_surjective` by Ce Shen.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal]
local notation "R" => TensorConstituents.ofFunctor k F
local notation "φ" => Units.map (Skeleton.monoidHom F)

theorem TensorConstituents.units_surjective
    (lift : ∀ x : SimpleClass D, IsTensorInvertible x.rep →
      ∃ i : SimpleClass C, IsTensorInvertible i.rep ∧ (R).occurs i x) :
    Function.Surjective (φ) := by
  intro u
  let X := (fromSkeleton D).obj u.val
  have hx : toSkeleton X = u := toSkeleton_fromSkeleton_obj _
  have inv := (isTensorInvertible_iff_isUnit X).mpr (hx ▸ u.isUnit)
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let := inv.simple
  obtain ⟨i,hi,r⟩ := lift (SimpleClass.of X) (inv.of_iso (SimpleClass.repOfIso X).symm)
  obtain ⟨e⟩ := TensorConstituents.iso_of_invertible k F r hi
  refine ⟨((isTensorInvertible_iff_isUnit i.rep).mp hi).unit,Units.ext ?_⟩
  exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨F.mapIso ((skeletonEquivalence C).counitIso.app i.rep) ≪≫
    e.symm ≪≫ SimpleClass.repOfIso X⟩).trans hx

namespace HasGeneralizedTambaraYamagamiRules
variable (h : HasGeneralizedTambaraYamagamiRules C)

include h in
/-- Multiplication by an odd lift of the unit turns any odd lift of
a given simple into an even lift of the same simple. -/
theorem invertible_lift_of_unit (rln : TensorRelation k C D)
    (surj : ∀ y, ∃ j, rln.occurs j y)
    {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    (r : rln.occurs i (fusionUnitClass k)) (x : SimpleClass D) :
    ∃ l : SimpleClass C, IsTensorInvertible l.rep ∧ rln.occurs l x := by
  obtain ⟨j,s⟩ := surj x
  by_cases hj : IsTensorInvertible j.rep
  · exact ⟨j,hj,s⟩
  let e : x.rep ≅ (fusionUnitClass k).rep ⊗ x.rep :=
    (λ_ _).symm ≪≫ whiskerRightIso (fusionUnitClassRepIso k).symm _
  obtain ⟨l,t,m⟩ := rln.mul r s (z := x)
    ⟨e.hom, fun z => id_nonzero x.rep (by simpa [z] using e.hom_inv_id.symm)⟩
  let := SimpleClass.fintype k C
  have p := h.product i.rep j.rep inferInstance inferInstance hi hj
  rw [← ClosedSimpleClasses.invertibles_property k C] at p
  exact ⟨l,p l m,t⟩

variable (dom : IsDominant F)
include h dom

theorem units_surjective_of_nonpointed (np : ¬ IsPointedTensorCategory (C := D)) :
    Function.Surjective (φ) := by
  apply TensorConstituents.units_surjective k F
  intro x hx
  obtain ⟨i,r⟩ := TensorConstituents.surjective_of_dominant k F dom x
  exact ⟨i,(h.invertible_iff_of_occurs k F dom np r).mp hx,r⟩

/-- A noninvertible lift of the unit forces a pointed target. Even
the images of the source lines suffice to generate that target. -/
theorem pointed_of_unit_occurs {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    (r : (R).occurs i (fusionUnitClass k)) :
    IsPointedTensorCategory (C := D) ∧ Function.Surjective (φ) := by
  have lift := h.invertible_lift_of_unit k (R).toTensorRelation
    (TensorConstituents.surjective_of_dominant k F dom) hi r
  refine ⟨?_,TensorConstituents.units_surjective k F (fun x _ => lift x)⟩
  intro X sx
  obtain ⟨l,t,m⟩ := lift (SimpleClass.of X)
  exact (TensorConstituents.invertible_of_occurs k F m t).of_iso (SimpleClass.repOfIso X)

end HasGeneralizedTambaraYamagamiRules
end CatLib

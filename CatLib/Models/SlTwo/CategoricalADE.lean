/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:04:54 +08:00
-/
module

public import CatLib.Models.SlTwo.ADE
public import CatLib.Modular.Invariant
public import CatLib.Models.SlTwo.Adjoint
public import CatLib.Modular.PositiveTwist

/-! # Physical invariants of the ribbon and Hilbert models of SU(2)

In both models we compute the twists on simple classes, check the vacuum,
and use the categorical Hopf matrix in weight order. Thus the ADE list
classifies matrices indexed by the actual simple classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Realization
variable (k : ℕ) {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (e : Weight k ≃ SimpleClass C)
    (v : e 0 = fusionUnitClass ℂ)
    (s : (r.sMatrix ℂ).submatrix e e = complexS k)
    (t : ∀ a, twistScalar ℂ r (e a) = twist k a)
include v s t

theorem invariant_of_labels (Z : Matrix (SimpleClass C) (SimpleClass C) ℂ) :
    r.IsInvariant ℂ Z ↔ ADE k (Z.submatrix e e) := by
  rw [RibbonStructure.IsInvariant,← IsModularInvariant.reindex_iff e 0 v,s,funext t]
  exact invariant_iff_ade k _

theorem invariant_ncard_of_labels :
    {Z | r.IsInvariant ℂ Z}.ncard = invariantCount k := by
  refine (IsModularInvariant.ncard_reindex e _ (IsInvariant k) ?_).trans (invariant_ncard k)
  intro Z
  exact (invariant_of_labels k r e v s t Z).trans (invariant_iff_ade k _).symm

end Realization

theorem RecouplingData.twistScalar_label {k : ℕ} (D : RecouplingData k) (a : Weight k) :
    twistScalar ℂ D.ribbon (D.labels a) = twist k a := by
  let i : (D.labels a).rep ≅ D.line a := SimpleClass.repOfIso (D.line a)
  exact twistScalar_of_iso (C := D.Category) (k := ℂ) D.ribbon (D.labels a) i (D.twist_line a)

namespace SU2
variable (k : ℕ)

theorem twistScalar_label (a : Weight k) :
    twistScalar ℂ (RibbonCategory.ribbon (C := SU2 k)) (labels k a) = twist k a :=
  (data k).twistScalar_label a

theorem hilbertLabel_zero : hilbertLabels k 0 = fusionUnitClass ℂ := by
  let e := SimpleClass.equivOfEquivalence (forgetBases k)
  apply e.injective
  change e (e.symm (labels k 0)) = _
  rw [Equiv.apply_symm_apply,label_zero]
  let F := (forgetBases k).functor
  let : F.Monoidal := inferInstanceAs
    (GradedHilbert.Recoupled.forget (data k).recoupling).Monoidal
  let X := (fusionUnitClass (C := Hilbert k) ℂ).rep
  let := simple_obj F X
  let := FusionCategory.simpleUnit (C := SU2 k) ℂ
  exact SimpleClass.of_eq_iff.mpr ⟨Functor.Monoidal.εIso F ≪≫
    F.mapIso (fusionUnitClassRepIso ℂ).symm⟩

theorem hilbertTwistScalar_label (a : Weight k) :
    twistScalar ℂ (RibbonCategory.ribbon (C := Hilbert k)) (hilbertLabels k a) =
      twist k a := by
  let e := SimpleClass.equivOfEquivalence (forgetBases k)
  let i := hilbertLabels k a
  have p : e i = labels k a := e.apply_symm_apply _
  let f : (forgetBases k).functor.obj i.rep ≅ line k a :=
    (SimpleClass.mapRepIso (forgetBases k).functor i).symm ≪≫
      eqToIso (congrArg SimpleClass.rep p) ≪≫ SimpleClass.repOfIso _
  apply twistScalar_of_iso _ i (Iso.refl _)
  apply (forgetBases k).functor.map_injective
  rw [forget_twist, Functor.map_smul]
  erw [(forgetBases k).functor.map_id]
  exact scalarTwist_iso _ f (twist_line k a)

section Ribbon
variable [Fintype (SimpleClass (SU2 k))]

theorem invariant_iff_ade (Z : Matrix (SimpleClass (SU2 k)) (SimpleClass (SU2 k)) ℂ) :
    (RibbonCategory.ribbon (C := SU2 k)).IsInvariant ℂ Z ↔
      ADE k (Z.submatrix (labels k) (labels k)) :=
  invariant_of_labels k _ _ (label_zero k) (sMatrix_eq k) (twistScalar_label k) Z

theorem invariant_ncard :
    {Z | (RibbonCategory.ribbon (C := SU2 k)).IsInvariant ℂ Z}.ncard = invariantCount k :=
  invariant_ncard_of_labels k _ _ (label_zero k) (sMatrix_eq k) (twistScalar_label k)

end Ribbon

section Unitary
variable [Fintype (SimpleClass (Hilbert k))]

theorem hilbert_invariant_iff_ade
    (Z : Matrix (SimpleClass (Hilbert k)) (SimpleClass (Hilbert k)) ℂ) :
    (RibbonCategory.ribbon (C := Hilbert k)).IsInvariant ℂ Z ↔
      ADE k (Z.submatrix (hilbertLabels k) (hilbertLabels k)) :=
  invariant_of_labels k _ _ (hilbertLabel_zero k) (hilbert_sMatrix k)
    (hilbertTwistScalar_label k) Z

theorem hilbert_invariant_ncard :
    {Z | (RibbonCategory.ribbon (C := Hilbert k)).IsInvariant ℂ Z}.ncard = invariantCount k :=
  invariant_ncard_of_labels k _ _ (hilbertLabel_zero k) (hilbert_sMatrix k)
    (hilbertTwistScalar_label k)

end Unitary
end SU2
end CatLib.SlTwo

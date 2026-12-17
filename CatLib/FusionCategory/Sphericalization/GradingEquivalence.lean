/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:19:48 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.TensorCategory.Semisimple.Grading
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Universal grading groups along tensor equivalences -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GrothendieckRing
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
local notation "L" => SimpleClass.equivOfEquivalence F.asEquivalence
local notation "d" => semisimpleUniversalGrading ℂ
local notation "B" => compositionPositiveBasis ℂ

theorem composition_ne_iff_fusion {A : Type*} [Category* A] [FusionCategory ℂ A]
    (i j l : SimpleClass A) :
    (B).coeff i j l ≠ 0 ↔ fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0 := by
  rw [composition_coeff_ne_zero_iff ℂ (IsMultifusionCategory.semisimple ℂ),
    fusionMultiplicity, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]

theorem gradingEquiv_coeff (i j l : SimpleClass C) :
    (B).coeff (L i) (L j) (L l) ≠ 0 ↔ (B).coeff i j l ≠ 0 := by
  let e (a : SimpleClass C) : (L a).rep ≅ F.obj a.rep := SimpleClass.mapRepIso F a
  rw [composition_ne_iff_fusion, composition_ne_iff_fusion,
    fusionMultiplicity_congr ℂ (e i) (e j) (e l), fusionMultiplicity_map]

/-- A linear tensor equivalence induces an isomorphism of universal grading groups. -/
def gradingEquiv : semisimpleUniversalGradingGroup ℂ C ≃* semisimpleUniversalGradingGroup ℂ D :=
  let γ : SemisimpleGrading ℂ C (semisimpleUniversalGradingGroup ℂ D) := {
    degree i := (d D).degree (L i)
    mul_degree i j l h := (d D).mul_degree _ _ _ ((gradingEquiv_coeff F i j l).mpr h) }
  let δ : SemisimpleGrading ℂ D (semisimpleUniversalGradingGroup ℂ C) := {
    degree i := (d C).degree ((L).symm i)
    mul_degree i j l h := (d C).mul_degree _ _ _ ((gradingEquiv_coeff F _ _ _).mp
      (by simpa only [Equiv.apply_symm_apply] using h)) }
  { toFun := γ.lift _
    invFun := δ.lift _
    left_inv := by
      intro g
      obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful ℂ
        (IsMultifusionCategory.semisimple ℂ) g
      rw [show γ.lift _ ((d C).degree i) = (d D).degree (L i) from γ.lift_degree _ _]
      exact (δ.lift_degree _ (L i)).trans (by simp [δ])
    right_inv := by
      intro g
      obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful ℂ
        (IsMultifusionCategory.semisimple ℂ) g
      rw [show δ.lift _ ((d D).degree i) = (d C).degree ((L).symm i) from δ.lift_degree _ _]
      exact (γ.lift_degree _ ((L).symm i)).trans (by simp [γ])
    map_mul' := map_mul _ }

theorem gradingEquiv_apply (i : SimpleClass C) (j : SimpleClass D) (e : F.obj i.rep ≅ j.rep) :
    gradingEquiv F ((d C).degree i) = (d D).degree j := by
  have he : L i = j := (SimpleClass.of_rep (L i)).symm.trans
    ((SimpleClass.of_eq_iff.mpr ⟨SimpleClass.mapRepIso F i ≪≫ e⟩).trans j.of_rep)
  rw [← he]
  let γ : SemisimpleGrading ℂ C (semisimpleUniversalGradingGroup ℂ D) := {
    degree x := (d D).degree (L x)
    mul_degree x y z h := (d D).mul_degree _ _ _ ((gradingEquiv_coeff F x y z).mpr h) }
  exact γ.lift_degree _ _

end CatLib

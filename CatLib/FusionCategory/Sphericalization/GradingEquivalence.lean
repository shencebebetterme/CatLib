/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:19:48 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.TensorCategory.Semisimple.Grading
public import CatLib.TensorCategory.Grothendieck.GradingTransport
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Universal grading groups along tensor equivalences -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GrothendieckRing
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]
local notation "L" => SimpleClass.equivOfEquivalence F.asEquivalence
local notation "d" => semisimpleUniversalGrading ℂ
local notation "B" => compositionPositiveBasis ℂ

theorem composition_ne_iff_fusion {A : Type*} [Category* A] [FusionCategory ℂ A]
    (i j l : SimpleClass A) :
    (B).coeff i j l ≠ 0 ↔ fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0 := by
  rw [composition_coeff_tensor, coordinates_hom ℂ (IsMultifusionCategory.semisimple ℂ)]
  simp [fusionMultiplicity]

theorem gradingEquiv_coeff (i j l : SimpleClass C) :
    (B).coeff (L i) (L j) (L l) ≠ 0 ↔ (B).coeff i j l ≠ 0 := by
  rw [composition_coeff_equivalence ℂ ℂ F]

/-- A tensor equivalence induces an isomorphism of universal grading groups. -/
def gradingEquiv : semisimpleUniversalGradingGroup ℂ C ≃* semisimpleUniversalGradingGroup ℂ D :=
  universalGradingOfEquivalence ℂ ℂ F

theorem gradingEquiv_apply (i : SimpleClass C) (j : SimpleClass D) (e : F.obj i.rep ≅ j.rep) :
    gradingEquiv F ((d C).degree i) = (d D).degree j := by
  have he : L i = j := (SimpleClass.of_rep (L i)).symm.trans
    ((SimpleClass.of_eq_iff.mpr ⟨SimpleClass.mapRepIso F i ≪≫ e⟩).trans j.of_rep)
  rw [← he]
  exact universalGradingOfEquivalence_degree ℂ ℂ F i

end CatLib

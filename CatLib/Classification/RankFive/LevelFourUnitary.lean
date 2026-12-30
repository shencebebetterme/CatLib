/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:35:03 +08:00
-/
module

public import CatLib.Models.SlTwo.LevelFour.Unitary
public import CatLib.Classification.RankFive.LevelFourComparisons
public import CatLib.Classification.UnitaryModels

/-! # Both level-four tensor classes are unitary

The negative-loop representative is the standard SU(2) Hilbert category.
The sign-twisted recoupling gives the positive-loop representative and a
unitary model for the Temperley–Lieb completion. This accounts for every
realization of the level-four fusion ring, without a chosen braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory TensorCategory GradedHilbert FusionTable TemperleyLieb
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
universe u v

/-- The Boolean index records whether the fundamental loop is positive. -/
def unitaryRepresentative : Bool → UnitaryRealization.{1,0} (RankFive.table_laws .su2Level4)
  | false => levelFourUnitary
  | true => Positive.unitaryRealization

theorem negative_equiv :
    IsTensorEquivalent ℂ (unitaryRepresentative false).C (SU2 4) :=
  (isTensorEquivalent_iff ℂ (SU2.Hilbert 4) (SU2 4)).mpr
    ⟨SU2.forgetBases 4,inferInstance,inferInstance,inferInstance⟩

theorem positive_equiv :
    IsTensorEquivalent ℂ (unitaryRepresentative true).C (Completion 4) :=
  Positive.unitaryModel.tensorEquivalent.trans
    ((temperleyLieb_iff Positive.labels Positive.table_eq).mpr Positive.loop_eq_sqrt)

theorem completion_unitary : Nonempty (UnitaryModel (Completion 4)) :=
  UnitaryModel.of_tensor_equivalence positive_equiv

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Weight 4 ≃ SimpleClass C) (h : categoryTable ℂ e = table 4)

theorem unitaryRepresentative_iff (b : Bool) :
    IsTensorEquivalent ℂ (unitaryRepresentative b).C C ↔
      loop e h = if b then (Real.sqrt 3 : ℂ) else -(Real.sqrt 3 : ℂ) := by
  cases b
  · exact Iff.trans
      ⟨fun f => f.symm.trans negative_equiv, fun f => negative_equiv.trans f.symm⟩ (su2_iff e h)
  · exact Iff.trans
      ⟨fun f => f.symm.trans positive_equiv, fun f => positive_equiv.trans f.symm⟩
      (temperleyLieb_iff e h)

include h in
theorem unique_unitary_model :
    ∃! b, IsTensorEquivalent ℂ (unitaryRepresentative b).C C := by
  rcases concrete_dichotomy e h with ⟨a,d⟩ | ⟨d,a⟩
  · refine ⟨false,negative_equiv.trans a.symm,?_⟩
    rintro (_|_) f
    · rfl
    exact (d (f.symm.trans positive_equiv)).elim
  · refine ⟨true,positive_equiv.trans d.symm,?_⟩
    rintro (_|_) f
    · exact (a (f.symm.trans negative_equiv)).elim
    rfl

include h in
/-- All complex fusion categories with this table have unitary models. -/
theorem unitarizable : Nonempty (UnitaryModel C) := by
  obtain ⟨_,f,_⟩ := unique_unitary_model e h
  exact UnitaryModel.of_tensor_equivalence f

include h in
theorem unitaryModel_iff : Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C :=
  UnitaryModel.iff_of_pseudoUnitary fun _ => unitarizable e h

end

theorem unitary_of_pseudoUnitary (P : Realization ℂ (RankFive.table_laws .su2Level4)) :
    IsPseudoUnitary P.C → Nonempty (UnitaryModel P.C) :=
  fun _ => unitarizable P.labels (P.table_eq.trans levelFour_table)

theorem recognize_unitary {C : Type*} [Category* C] [UFC C]
    (e : Weight 4 ≃ SimpleClass C) (h : categoryTable ℂ e = table 4) :
    ∃! b, ∃ (F : (unitaryRepresentative b).C ⥤ C) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F :=
  (existsUnique_congr fun _ => isTensorEquivalent_iff_unitary).mp (unique_unitary_model e h)

def unitaryClasses :
    Quotient (UnitaryRealization.tensorSetoid.{u,v} (RankFive.table_laws .su2Level4)) ≃ Bool :=
  UnitaryRealization.classesOfModels unitaryRepresentative fun P =>
    unique_unitary_model P.labels (P.table_eq.trans levelFour_table)

theorem unitary_card :
    UnitaryRealization.unitaryTensorCount (RankFive.table_laws .su2Level4) = 2 := by
  unfold UnitaryRealization.unitaryTensorCount
  rw [Nat.card_congr unitaryClasses]
  simp

end CatLib.SlTwo.LevelFour

/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:16:24 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.TensorTwist

/-! # Tensor classification of the symmetric-group rule in rank five

The two braided models give distinct tensor classes and exhaust the
unbraided problem. Each class has one braided lift up to equivalence.
The positive sign is the ordinary representation category, and the
negative sign is the equivariantization of the three-fermion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory FusionTable TensorCategory
attribute [local instance] BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
local notation "T" => RankFive.table RankFive.Model.repS4
local notation "laws" => table_laws RankFive.Model.repS4

section
variable {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
    {f : Fin 5 ≃ SimpleClass D} (k : categoryTable ℂ f = T)

theorem tensor_model_iff (b : Bool) :
    IsTensorEquivalent ℂ C (Model b) ↔
      binary.parameter e h = (RankFour.RepA4.spin b : ℂ) :=
  (binary.tensor_iff e h (model_table b).choose (model_table b).choose_spec).trans
    (by rw [model_parameter])

include h in
theorem tensor_normal_form : ∃! b, IsTensorEquivalent ℂ C (Model b) := by
  simp only [tensor_model_iff h]
  have y := binary.parameter_sq e h
  obtain ⟨b,hb⟩ : ∃ b, binary.parameter e h = (RankFour.RepA4.spin b : ℂ) := by
    rcases sq_eq_one_iff.mp y with u|u
    · exact ⟨false,u⟩
    · exact ⟨true,u⟩
  exact ⟨b,hb,fun j h' => RankFour.RepA4.spin_injective (Units.ext (h'.symm.trans hb))⟩

theorem tensor_ordinary_iff :
    IsTensorEquivalent ℂ C (FDRep ℂ (IntegralRule.repS4).group) ↔
      binary.parameter e h = 1 := by
  have m := ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ((model_ordinary_iff false).mpr rfl)).isTensorEquivalent
  exact (Iff.intro (fun t => t.trans m.symm) (fun t => t.trans m)).trans
    (tensor_model_iff h false)

include h in
theorem exists_braiding : Nonempty (BraidedCategory C) := by
  obtain ⟨b,t,_⟩ := tensor_normal_form h
  obtain ⟨E,m,_⟩ := (isTensorEquivalent_iff ℂ _ _).mp t
  exact ⟨BraidedCategory.ofFullyFaithful E.functor⟩

include h k in
theorem braided_iff_tensor [BraidedCategory C] [BraidedCategory D] :
    IsBraidedEquivalent ℂ C D ↔ IsTensorEquivalent ℂ C D := by
  refine ⟨fun u => u.isTensorEquivalent,fun t => ?_⟩
  obtain ⟨i,E⟩ := braided_model h
  obtain ⟨j,F⟩ := braided_model k
  have a := (isBraidedEquivalent_iff_nonempty ℂ _ _).mpr E
  have b := (isBraidedEquivalent_iff_nonempty ℂ _ _).mpr F
  have u := (tensor_normal_form h).unique a.isTensorEquivalent (t.trans b.isTensorEquivalent)
  subst j
  exact a.trans b.symm

end

abbrev tensorRel := Realization.tensorSetoid.{1,0,0} ℂ laws

theorem tensorInvariant_model (b : Bool) :
    binary.tensorInvariant (realization b).toRealization = (RankFour.RepA4.spin b : ℂ) :=
  (binary.parameter_independent (realization b).labels (realization b).table_eq
    (model_table b).choose (model_table b).choose_spec).trans (model_parameter b)

theorem tensor_classification :
    ClassifiedBy tensorRel binary.tensorInvariant (fun z => z ^ 2 = 1) :=
  binary.classification_of_opposite (realization false).toRealization
    (realization true).toRealization (by rw [tensorInvariant_model,tensorInvariant_model]; rfl)

theorem tensor_conjugate (P : Realization ℂ laws) (σ : ℂ ≃+* ℂ) :
    (Realization.tensorSetoid ℂ laws).r P (P.conjugate σ) := by
  rw [binary.tensor_rel_iff, binary.tensorInvariant_conjugate]
  rcases sq_eq_one_iff.mp (binary.tensorInvariant_sq P) with h|h <;> simp [h]

universe u v
/-- Forgetting the braiding identifies no two braided classes. -/
def forgetBraidingEquiv :
    Quotient (BraidedRealization.braidedSetoid.{u,v,0} ℂ laws) ≃
      Quotient (Realization.tensorSetoid.{u,v,0} ℂ laws) :=
  BraidedRealization.forgetEquiv ℂ laws (fun P => exists_braiding P.table_eq)
    (fun P Q => (braided_iff_tensor P.table_eq Q.table_eq).mpr)

theorem forgetBraiding_bijective :
    Function.Bijective (BraidedRealization.forgetBraiding.{u,v,0} ℂ laws) :=
  forgetBraidingEquiv.bijective

def tensorClasses : Quotient tensorRel ≃ Bool :=
  forgetBraidingEquiv.symm.trans braidedClasses

theorem card_tensor : Nat.card (Quotient tensorRel) = 2 :=
  (Nat.card_congr tensorClasses).trans (by simp)

theorem braiding_fiber (q : Quotient (Realization.tensorSetoid.{u,v,0} ℂ laws)) :
    Nat.card {p // BraidedRealization.forgetBraiding ℂ laws p = q} = 1 :=
  forgetBraiding_bijective.natCard_fiber q

end CatLib.RankFive.RepS4

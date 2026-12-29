/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:23:27 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Recognition
public import CatLib.Classification.RankThree.EvenE6.Invariants
public import CatLib.FusionCategory.Frobenius.SlotOrbit
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.Classification.ModelClasses

/-! # Tensor categorifications of the even E₆ fusion rules

The four classes of Hagge–Hong, *Some non-braided fusion categories
of rank 3*, Theorem 1, are recovered with no pivotal or unitarity
assumption. The quotient forgets the labeling of the simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open CategoryTheory RankThree FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Parameter

/-- Distinct parameters give inequivalent tensor categories. The functor
need not be given with any identification of simple labels. -/
theorem equivalent_iff (a b : Parameter) :
    IsTensorEquivalent ℂ a.Space b.Space ↔ a = b := by
  constructor
  · intro h
    obtain ⟨E,m,ad,l⟩ := (isTensorEquivalent_iff ..).mp h
    obtain ⟨u,hu⟩ := Frobenius.BraidCoordinates.exists_gauge_of_lines a.model b.model
      E.functor (a.lines b E)
    exact eq_of_gauge u hu
  · rintro rfl
    exact (isTensorEquivalent_iff ..).mpr
      ⟨CategoryTheory.Equivalence.refl,inferInstance,
        inferInstanceAs (𝟭 a.Space).Additive,inferInstanceAs ((𝟭 a.Space).Linear ℂ)⟩

/-- Each conjugate realizes the given ordered based ring. -/
def realization (a : Parameter) : Realization.{1,0} ℂ (table_laws .evenE6) :=
  Realization.ofTable ℂ _ a.Space a.numbering a.table_eq

end Parameter

/-- Classification for arbitrary object and morphism universes. -/
theorem exists_unique {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 3 ≃ SimpleClass C) (h : categoryTable ℂ e = table .evenE6) :
    ∃! a : Parameter, IsTensorEquivalent ℂ a.Space C := by
  obtain ⟨a,ha⟩ := classified e h
  exact ⟨a,ha,fun b hb => (b.equivalent_iff a).mp (hb.trans ha.symm)⟩

theorem tensor_realization (P : Realization.{1,0} ℂ (table_laws .evenE6)) :
    ∃! a : Parameter, (Realization.tensorSetoid ℂ (table_laws .evenE6)).r a.realization P := by
  simp only [Realization.tensorSetoid_iff]
  exact exists_unique P.labels P.table_eq

theorem tensor_classified :
    ClassifiedBy (Realization.tensorSetoid.{1,0} ℂ (table_laws .evenE6))
      (fun P => (tensor_realization P).choose) (fun _ => True) :=
  ClassifiedBy.ofModels Parameter.realization tensor_realization

/-- The actual quotient by linear tensor equivalences. -/
def tensorClasses :
    Quotient (Realization.tensorSetoid.{1,0} ℂ (table_laws .evenE6)) ≃ Parameter :=
  tensor_classified.labelsEquiv

@[simp] theorem tensorClasses_realization (a : Parameter) :
    tensorClasses (Quotient.mk _ a.realization) = a :=
  ((tensor_realization a.realization).choose_spec.2 a ((Realization.tensorSetoid ℂ (table_laws .evenE6)).refl _)).symm

/-- Four tensor categories up to equivalence, one for each Galois choice. -/
theorem tensor_card :
    Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ (table_laws .evenE6))) = 4 :=
  (Nat.card_congr tensorClasses).trans Parameter.card

end CatLib.EvenE6

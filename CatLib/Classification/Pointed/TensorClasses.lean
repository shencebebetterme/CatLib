/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:03:36 +08:00
-/
module

public import CatLib.Classification.Pointed.Tensor
public import CatLib.Classification.Modular.Pointed.Catalog
public import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-! # Tensor classes of pointed categorifications

Count genuine tensor equivalence classes, first among all fusion categories
with given rank and invertible simples, then among all categorifications
of each of the five group-ring entries of the modular catalog. The latter
realizations need not themselves be modular, or even admit a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace TensorLabel

theorem rank_of_equivalent {C : Type*} [Category* C] [FusionCategory ℂ C]
    {a : TensorLabel} (h : IsTensorEquivalent ℂ a.Model C) :
    a.rank = Nat.card (SimpleClass C) := by
  obtain ⟨F,_,_,e⟩ := h
  exact a.rank_model.symm.trans (Nat.card_congr (SimpleClass.equivOfEquivalence F.asEquivalence))

theorem equiv_iff {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D]
    [FusionCategory ℂ D] {a b : TensorLabel} (ha : IsTensorEquivalent ℂ a.Model C)
    (hb : IsTensorEquivalent ℂ b.Model D) : IsTensorEquivalent ℂ C D ↔ a = b :=
  ⟨fun h => unique (ha.trans h) hb,
    fun h => ha.symm.trans (((tensor_iff_eq _ _).mpr h).trans hb)⟩

/-- The row as an actual categorification with a based-ring identification. -/
def realization (a : TensorLabel) :
    FusionTable.Realization.{1,0,0} ℂ a.1.rule.entry.laws := by
  let := SimpleClass.fintype ℂ a.Model
  exact { C := a.Model
          identification := ((categorification_iff_relabels ℂ a.1.rule.entry.laws).mpr
            (a.1.relabels.trans (a.groupOfSimples.relabels ℂ)).symm).some }

end TensorLabel

/-- All pointed fusion categories of rank `n` in the standard complex universes. -/
abbrev PointedAt (n : ℕ) :=
  {P : FusionModel.{1,0,0} ℂ //
    IsPointedTensorCategory (C := P.carrier) ∧ Nat.card (SimpleClass P.carrier) = n}

def tensorSetoid (n : ℕ) : Setoid (PointedAt n) :=
  (FusionModel.tensorSetoid ℂ).comap Subtype.val

section Rank
variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)

include lo hi in
theorem PointedAt.classification (P : PointedAt n) :
    ∃! a : TensorLabel, IsTensorEquivalent ℂ a.Model P.val.carrier := by
  let := PointedFusionCategory.ofExisting ℂ P.val.carrier P.property.1
  exact tensor_classification P.val.carrier (P.property.2.symm ▸ lo) (P.property.2.symm ▸ hi)

theorem tensor_classified : ClassifiedBy (tensorSetoid n)
    (fun P => (PointedAt.classification lo hi P).choose) (fun a => a.rank = n) where
  exists_iff a := by
    constructor
    · intro h
      let P : PointedAt n := ⟨{ carrier := a.Model },a.groupOfSimples.isPointed,a.rank_model.trans h⟩
      exact ⟨P,TensorLabel.unique (PointedAt.classification lo hi P).choose_spec.1
        ((a.tensor_iff_eq a).mpr rfl)⟩
    · rintro ⟨P,rfl⟩
      exact (TensorLabel.rank_of_equivalent
        (PointedAt.classification lo hi P).choose_spec.1).trans P.property.2
  equiv_iff P Q := (tensorFamilySetoid_iff ℂ (fun A : PointedAt n => A.val.carrier) P Q).trans
    (TensorLabel.equiv_iff (PointedAt.classification lo hi P).choose_spec.1
      (PointedAt.classification lo hi Q).choose_spec.1)

def tensorClasses : Quotient (tensorSetoid n) ≃ {a : TensorLabel // a.rank = n} :=
  (tensor_classified lo hi).classesEquiv

end Rank

theorem exact_tensor_counts :
    Nat.card (Quotient (tensorSetoid 2)) = 2 ∧
    Nat.card (Quotient (tensorSetoid 3)) = 3 ∧
    Nat.card (Quotient (tensorSetoid 4)) = 8 ∧
    Nat.card (Quotient (tensorSetoid 5)) = 3 := by
  have h (n : ℕ) (a : 2 ≤ n) (b : n ≤ 5) :
      Nat.card (Quotient (tensorSetoid n)) = Fintype.card {x : TensorLabel // x.rank = n} :=
    (Nat.card_congr (tensorClasses a b)).trans Nat.card_eq_fintype_card
  rw [h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 4 (by decide) (by decide),h 5 (by decide) (by decide)]
  decide +kernel

namespace Shape

variable (s : Shape)

theorem tensor_realization (P : FusionTable.Realization ℂ s.rule.entry.laws) :
    ∃! i : Fin s.tensorCount, IsTensorEquivalent ℂ (TensorLabel.Model ⟨s,i⟩) P.C :=
  s.tensor_classification (s.realization_group P).choose_spec

theorem tensor_classified :
    ClassifiedBy (FusionTable.Realization.tensorSetoid.{1,0,0} ℂ s.rule.entry.laws)
      (fun P => (s.tensor_realization P).choose) (fun _ => True) where
  exists_iff i := by
    refine iff_of_true trivial ?_
    let a : TensorLabel := ⟨s,i⟩
    exact ⟨a.realization,((s.tensor_realization a.realization).choose_spec.2 i
        ((a.tensor_iff_eq a).mpr rfl)).symm⟩
  equiv_iff P Q := by
    rw [FusionTable.Realization.tensorSetoid_iff, TensorLabel.equiv_iff
      (s.tensor_realization P).choose_spec.1 (s.tensor_realization Q).choose_spec.1]
    exact ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, fun e => by rw [e]⟩

/-- An actual quotient of all realizations, forgetting the chosen numbering
when comparing the underlying tensor categories. -/
def tensorClasses :
    Quotient (FusionTable.Realization.tensorSetoid.{1,0,0} ℂ s.rule.entry.laws) ≃
      Fin s.tensorCount :=
  s.tensor_classified.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => trivial)

theorem tensor_card :
    Nat.card (Quotient (FusionTable.Realization.tensorSetoid.{1,0,0} ℂ s.rule.entry.laws)) =
      s.tensorCount :=
  (Nat.card_congr s.tensorClasses).trans (Nat.card_fin _)

end Shape
end CatLib.LowRankPointed

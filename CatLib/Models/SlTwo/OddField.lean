/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:57:59 +08:00
-/
module

public import CatLib.Models.SlTwo.OddCoordinates
public import CatLib.FusionCategory.Witt.FieldRules
public import CatLib.FusionCategory.SuperWitt.FieldComparison

/-! # The odd level SU(2) rule in characteristic zero

Over any algebraically closed field the nondegenerate categories of this
rule are already anisotropic. Their superizations retain precisely the
adjoint label. In the generated subgroup the unique finite summand has
order four and comes from twice the semion class.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Witt FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

namespace SlTwo.OddWitt
variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)

/-- The factors are realized over the ground field, using the common scalar comparison. -/
abbrev modelOver (x : Label ℓ) := (model odd pos x).overField k

theorem classificationOver : ClassifiesRule (table ℓ) (modelOver k odd pos) :=
  (classification odd pos).overField k

theorem modelOver_value (x : Label ℓ) :
    fieldComparison k (classOf (modelOver k odd pos x)) = value odd pos x :=
  ((model odd pos x).overField_class k).trans (model_class odd pos x)

theorem super_eq_over_iff (x y : Label ℓ) :
    SuperWitt.baseChange k (classOf (modelOver k odd pos x)) =
      SuperWitt.baseChange k (classOf (modelOver k odd pos y)) ↔ x.1 = y.1 := by
  rw [← (SuperWitt.fieldComparison k).injective.eq_iff,
    SuperWitt.fieldComparison_baseChange,SuperWitt.fieldComparison_baseChange,
    modelOver_value,modelOver_value,super_eq_iff]

theorem unique_form {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (h : Relabels (categoryRule k C) (table ℓ)) (nd : IsMugerNondegenerate C) :
    ∃! x, Nonempty (LinearBraidedEquivalence k C (modelOver k odd pos x).C) :=
  (classificationOver k odd pos).unique_realization h nd

include odd pos

theorem order_over {X : Model k} (h : RealizesRule (table ℓ) X) :
    addOrderOf (classOf X) = 0 := by
  rw [← (fieldComparison k).addOrderOf_eq,← X.complexRepresentative_class]
  exact order odd pos (X.complexRepresentative_realizes.mpr h)

theorem card_braided_over :
    Nat.card (Quotient (modelEquivalence (fun X : Model k => RealizesRule (table ℓ) X))) =
      2 * (ℓ+2).totient :=
  (classificationOver k odd pos).card_braided.trans (card_label ℓ)

theorem card_witt_over :
    Nat.card {x : WittGroup k // ∃ X : Model k, RealizesRule (table ℓ) X ∧ classOf X = x} =
      2 * (ℓ+2).totient :=
  (classificationOver k odd pos).card_witt.trans (card_label ℓ)

theorem card_super_over :
    Nat.card {x : SuperWittGroup k // ∃ X : Model k, RealizesRule (table ℓ) X ∧
      SuperWitt.baseChange k (classOf X) = x} = (ℓ+2).totient :=
  (Nat.card_congr (Equiv.subtypeEquiv (SuperWitt.fieldComparison k).toEquiv
    (fun x => (SuperWitt.fieldComparison_rule k x (table ℓ)).symm))).trans (card_super odd pos)

def coordinatesOver :
    ((Fin ((ℓ+2).totient/2) → ℤ) × ZMod 4) ≃+ ruleSubgroup k (table ℓ) :=
  (coordinates odd pos).trans (comparisonSubgroup k (fieldComparison_ruleSubgroup k (table ℓ)))

def superCoordinatesOver :
    (Fin ((ℓ+2).totient/2) → ℤ) ≃+ (ruleSubgroup k (table ℓ)).map (SuperWitt.baseChange k) :=
  (superCoordinates odd pos).trans
    (SuperWitt.comparisonSubgroup k (fieldComparison_ruleSubgroup k (table ℓ)))

theorem torsion_over_iff {x : WittGroup k} (h : x ∈ ruleSubgroup k (table ℓ)) :
    IsOfFinAddOrder x ↔ x ∈ AddSubgroup.zmultiples
      (4 • classOf (Ising.model.overField k)) := by
  have b : fieldComparison k x ∈ subgroup ℓ := by
    change fieldComparison k x ∈ ruleSubgroup ℂ (table ℓ)
    rw [← fieldComparison_ruleSubgroup k]
    exact ⟨x,h,rfl⟩
  rw [← addOrderOf_pos_iff,← (fieldComparison k).addOrderOf_eq,addOrderOf_pos_iff, torsion_iff odd pos b,
    AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
  exact exists_congr fun i => by
    rw [← (fieldComparison k).injective.eq_iff (b:=x),
      map_zsmul,map_nsmul,Model.overField_class]

end SlTwo.OddWitt
end CatLib

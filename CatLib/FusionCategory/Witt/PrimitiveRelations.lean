/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:13:42 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimitiveMeasurements

/-! # All relations from the twists of actual simple factors

For a primitive rule, comparing two products in the ordinary or
super-Witt group reduces to counting each scalar against its inverse.
This test also separates an arbitrary pointed and Ising contribution.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory PropertySProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} {t : FusionTable n} {i : Fin n} {X : Model k} {z : k}
    {L M : List (Model k)} {v w : List k}

/-- The oriented multiplicity at a scalar in a list of twists. -/
def twistMultiplicity (v : List k) (z : k) : ℤ :=
  (v.count z : ℤ) - v.count z⁻¹

omit [CharZero k] in
private theorem unmeasured_twist (h : List.Forall₂ (HasTwist t i) L v)
    (q : ¬ ∃ X : Model k, HasTwist t i X z) : twistMultiplicity v z = 0 := by
  induction h with
  | nil => simp [twistMultiplicity]
  | @cons Y y L v p _ ih =>
    have e : y ≠ z := fun r => q ⟨Y,r ▸ p⟩
    have f : y ≠ z⁻¹ := fun r => q ⟨Y.reverse,by simpa only [r,inv_inv] using p.reverse⟩
    simpa [twistMultiplicity,List.count_cons,e,f] using ih

private theorem unmeasured_class (h : List.Forall₂ (HasTwist t i) L v) {x : WittGroup k}
    (q : ¬ ∃ (X : Model k) (z : k), HasTwist t i X z ∧ classOf X = x) :
    signedMultiplicity L x = 0 := by
  induction h with
  | nil => simp [signedMultiplicity]
  | @cons Y y L v p _ ih =>
    have e : classOf Y ≠ x := fun r => q ⟨Y,y,p,r⟩
    have f : classOf Y ≠ -x := fun r => q ⟨Y.reverse,_,p.reverse,by rw [reverse_class,r,neg_neg]⟩
    simpa [signedMultiplicity,List.count_cons,e,f] using ih

namespace PrimitiveRule
variable {F : PrimitiveFamily m} {d : ℕ} (a : PrimitiveRule F t i d)
include a

theorem signedMultiplicity_eq (h : List.Forall₂ (HasTwist t i) L v) (p : HasTwist t i X z) :
    signedMultiplicity L (classOf X) = twistMultiplicity v z := by
  induction h with
  | nil => simp [signedMultiplicity,twistMultiplicity]
  | cons q _ ih =>
    simp only [signedMultiplicity,twistMultiplicity,List.map_cons,List.count_cons,beq_iff_eq,
      a.same_twist q p,a.inverse_twist q p,Nat.cast_add] at ih ⊢
    omega

variable (h : List.Forall₂ (HasTwist t i) L v) (g : List.Forall₂ (HasTwist t i) M w)
include h g

theorem products_eq_iff :
    classOf (Model.tensorList L) = classOf (Model.tensorList M) ↔
      ∀ z, twistMultiplicity v z = twistMultiplicity w z := by
  obtain ⟨l,r⟩ := a.measured_letters h
  obtain ⟨s,b⟩ := a.measured_letters g
  rw [equal_iff_signed l s r b]
  constructor
  · intro e z
    by_cases u : ∃ X : Model k, HasTwist t i X z
    · obtain ⟨X,p⟩ := u
      rw [← a.signedMultiplicity_eq h p,← a.signedMultiplicity_eq g p,e]
    rw [unmeasured_twist h u,unmeasured_twist g u]
  intro e x
  by_cases u : ∃ (X : Model k) (z : k), HasTwist t i X z ∧ classOf X = x
  · obtain ⟨X,z,p,rfl⟩ := u
    rw [a.signedMultiplicity_eq h p,a.signedMultiplicity_eq g p,e]
  rw [unmeasured_class h u,unmeasured_class g u]

theorem super_products_eq_iff :
    SuperWitt.baseChange k (classOf (Model.tensorList L)) =
      SuperWitt.baseChange k (classOf (Model.tensorList M)) ↔
      ∀ z, twistMultiplicity v z = twistMultiplicity w z := by
  have l := (a.measured_letters h).1
  have s := (a.measured_letters g).1
  rw [SuperWitt.propertyS_words_eq_iff l s,← equal_iff l s,a.products_eq_iff h g]

theorem mixed_products_eq_iff {x y : WittGroup k}
    (hx : x ∈ pointedSubgroup k ⊔ isingSubgroup k)
    (hy : y ∈ pointedSubgroup k ⊔ isingSubgroup k) :
    classOf (Model.tensorList L) + x = classOf (Model.tensorList M) + y ↔
      x = y ∧ ∀ z, twistMultiplicity v z = twistMultiplicity w z := by
  have l := (a.measured_letters h).1
  have s := (a.measured_letters g).1
  rw [mixed_iff l s hx hy,← equal_iff l s,a.products_eq_iff h g]

end PrimitiveRule
end CatLib.Witt

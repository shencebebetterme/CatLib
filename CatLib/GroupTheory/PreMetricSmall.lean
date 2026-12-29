/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:01:43 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricReduction

/-! # Small metric groups

Below order nine each isotropic subgroup has order at most two, so it has
a unique generator. Below order eight every proper condensation has
trivial reduction and the ambient group has order four.
-/

@[expose] public section
noncomputable section
namespace CatLib.PreMetricForm
variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommGroup G] [Finite G]
    {Q : PreMetricForm k G} {H : Subgroup G} (h : Q.IsIsotropic H) (nd : Q.IsMetric)
    (small : Nat.card G < 9)

include h nd small in
theorem IsIsotropic.card_eq_two (ne : H ≠ ⊥) :
    Nat.card H = 2 := by
  have lo := H.one_lt_card_iff_ne_bot.mpr ne
  have hi : Nat.card H ^ 2 < 9 := by
    have d : 0 < Nat.card (Q.Reduction H) := Nat.card_pos
    apply lt_of_le_of_lt _ small
    rw [← h.card_reduction_mul_sq nd]
    exact Nat.le_mul_of_pos_left _ d
  nlinarith

include h nd in
theorem IsIsotropic.card_eq_four (bound : Nat.card G < 8) (ne : H ≠ ⊥) :
    Nat.card G = 4 := by
  have sz := h.card_reduction_mul_sq nd
  rw [h.card_eq_two nd (by omega) ne] at sz
  have : 0 < Nat.card G := Nat.card_pos
  omega

include h nd small in
theorem IsIsotropic.unique_generator : ∃! x : G, Subgroup.zpowers x = H := by
  by_cases e : H = ⊥
  · exact ⟨1,Subgroup.zpowers_eq_bot.mpr rfl |>.trans e.symm,
      fun y hy => Subgroup.zpowers_eq_bot.mp (hy.trans e)⟩
  have size := h.card_eq_two nd small e
  obtain ⟨x,hx,u⟩ := (Nat.card_eq_two_iff' (1 : H)).mp size
  refine ⟨x.val,Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property) ?_,?_⟩
  · rw [size]
    apply (Subgroup.zpowers x.val).one_lt_card_iff_ne_bot.mpr
    exact fun z => hx (Subtype.ext (Subgroup.zpowers_eq_bot.mp z))
  · intro y hy
    have mem := Subgroup.zpowers_le.mp hy.le
    have ne : y ≠ 1 := fun z => e (hy.symm.trans (Subgroup.zpowers_eq_bot.mpr z))
    exact congrArg Subtype.val (u ⟨y,mem⟩ (fun z => ne (congrArg Subtype.val z)))

include nd small in
/-- Below order nine the isotropic elements, including the identity,
index the entire list of isotropic subgroups without repetition. -/
def IsMetric.isotropicGenerators :
    {x : G // Q.q x = 1} ≃ Q.IsotropicSubgroups where
  toFun x := ⟨Subgroup.zpowers x.val,Q.isIsotropic_zpowers_iff.mpr x.property⟩
  invFun K := ⟨(K.property.unique_generator nd small).choose,
    Q.isIsotropic_zpowers_iff.mp (by
      rw [(K.property.unique_generator nd small).choose_spec.1]
      exact K.property)⟩
  left_inv x := by
    have h := (Q.isIsotropic_zpowers_iff.mpr x.property).unique_generator nd small
    exact Subtype.ext (h.choose_spec.2 x.val rfl).symm
  right_inv K := Subtype.ext (K.property.unique_generator nd small).choose_spec.1

end CatLib.PreMetricForm

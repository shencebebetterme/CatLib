/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:16:57 +08:00
-/
module

public import CatLib.Classification.Pointed.Periods
public import CatLib.Classification.Pointed.TensorClasses
public import CatLib.Classification.Pointed.Realizations

/-! # The forgetful map from braided to tensor classes

Over cyclic groups the period is the appropriate power of the diagonal
on a generator. For the Klein group the three squares of the diagonal
give the three cyclic restrictions. This determines which ordinary
associator appears after forgetting the braiding and the twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Shape
open CategoryTheory TensorCategory FusionTable GroupIndicator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The ordinary tensor row of a braided row. On the Klein group a
nontrivial restriction occurs on exactly two elements or on none. -/
def forgetIndex : (s : Shape) → Fin s.braidedCount → Fin s.tensorCount
  | cyclicTwo => fun i => if i.val < 2 then 1 else 0
  | cyclicThree | cyclicFive => fun _ => 0
  | cyclicFour => fun i => if i.val < 4 then 2 else 0
  | kleinFour => fun i => if 2 ≤ i.val ∧ i.val < 5 ∨ 7 ≤ i.val then 2 else 0

private theorem minus_one {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : 2 • a = 0) (hne : a ≠ 0) : root a = -1 := by
  have h : (root a : ℂ)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← root_nsmul,ha,root_zero,Units.val_one]
  exact Units.ext ((sq_eq_one_iff.mp h).resolve_left fun e =>
    hne (root_injective ((Units.ext e).trans root_zero.symm)))

/-- Even with different denominators, order-two roots are identified by
whether their exponents vanish. -/
private theorem roots_agree {m n : ℕ} [NeZero m] [NeZero n] {a : ZMod m} {b : ZMod n}
    (h : 2 • a = 0 ∧ 2 • b = 0 ∧ (a = 0 ↔ b = 0)) : root a = root b := by
  by_cases ha : a = 0
  · rw [ha,h.2.2.mp ha,root_zero,root_zero]
  · exact (minus_one h.1 ha).trans (minus_one h.2.1 (mt h.2.2.mpr ha)).symm

private theorem forget_periods (s : Shape) : ∀ i, ∃ j, ∀ g,
    let a := s.period • (s.preTable ⟨i,0⟩).q g
    let b := s.restriction (s.tensorRow (s.forgetIndex i)) (s.move j g)
    2 • a = 0 ∧ 2 • b = 0 ∧ (a = 0 ↔ b = 0) := by
  cases s <;> decide +kernel

variable (s : Shape)

/-- The braided representatives realize explicit classes in ordinary
third cohomology, modulo relabeling by a group automorphism. -/
theorem forget_model (i : Fin s.braidedCount) :
    IsTensorEquivalent ℂ (s.BraidedModel i) (TensorLabel.Model ⟨s,s.forgetIndex i⟩) := by
  let v := s.preCocycle i
  let a := s.tensorRow (s.forgetIndex i)
  obtain ⟨j,hj⟩ := s.forget_periods i
  refine (TwistedGradedVec.isTensorEquivalent_iff v.property.pentagon (s.law a)).mpr
    ⟨s.aut j,(s.class_eq_iff_period _ _).mpr ?_⟩
  intro g
  rw [← factor_map (s.associator a) (s.aut j).toMonoidHom, s.factor_eq, factor_nat,
    v.property.period g (s.pow_period g)]
  change (s.preCocycle i).val.2 g g ^ s.period = _
  rw [s.preCocycle_self]
  change root ((s.preTable ⟨i,0⟩).q g) ^ s.period = _
  rw [← root_nsmul]
  exact roots_agree (hj g)

/-- Identify the actual tensor equivalence class after forgetting a
braiding on a realization, even if its numbering is changed. -/
theorem forget_braiding (P : BraidedRealization ℂ s.rule.entry.laws) :
    (s.tensor_realization P.toRealization).choose =
      s.forgetIndex (s.braided_realization P).choose := by
  obtain ⟨E⟩ := (s.braided_realization P).choose_spec.1
  have h := (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩
  exact ((s.tensor_realization P.toRealization).choose_spec.2 _
    ((s.forget_model _).symm.trans h.isTensorEquivalent)).symm

theorem forget_to_tensor (P : RibbonRealization ℂ s.rule.entry.laws) :
    (s.tensor_realization P.toRealization).choose =
      s.forgetIndex (s.ribbon_realization P).choose.1 := by
  rw [← s.forget_ribbon]
  exact s.forget_braiding P.toBraidedRealization

end CatLib.LowRankPointed.Shape

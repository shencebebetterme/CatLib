/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:48:30 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.BraidedEquivalence
public import CatLib.FusionCategory.FSymbol.RibbonOfSymbols

/-! # The two twists on a braided Tambara–Yamagami category

The mixed monodromy fixes the twist of a group label to χ(a,a).
The scalar on the duality object is the inverse exchange in the
vacuum channel, with either sign. Both signs obey duality. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory FSymbol IsSymmetricBicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The sign of the product of the duality twist with its vacuum exchange. -/
abbrev TwistSign := {s : ℂ // s^2 = 1}

theorem card_twistSign : Nat.card TwistSign = 2 :=
  Complex.natCard_pow_eq 2 one_ne_zero

namespace BraidingParameter
variable {A : Type*} [AddCommGroup A] [Fintype A]
    {χ : A → A → ℂˣ} {τ : ℂ} [IsParameterPair χ τ]
    (p : BraidingParameter χ τ)

/-- Candidate twist table for a fixed exchange parameter. -/
def twistTable (s : TwistSign) : Label A → ℂ
  | .grp a => χ a a
  | .duality => s.val / p.α

theorem twistTable_ne_zero (s : TwistSign) (a : Label A) : p.twistTable s a ≠ 0 := by
  cases a
  · exact Units.ne_zero _
  · refine div_ne_zero ?_ p.α_ne_zero
    intro e
    have u := s.property
    simp [e] at u

include p in
theorem diagonal_mul (a b : A) : χ (a+b) (a+b) = χ a a * χ b b := by
  rw [map_add_left (χ:=χ),map_add_right (χ:=χ),map_add_right (χ:=χ),
    IsSymmetricBicharacter.symm (χ:=χ) b a, mul_assoc, ← mul_assoc (χ a b),p.pairing_sq,one_mul]

include p in
theorem diagonal_sq (a : A) : (χ a a : ℂ) ^ 2 = 1 := by
  rw [pow_two,← Units.val_mul,p.pairing_sq,Units.val_one]

variable [DecidableEq A]

theorem group_monodromy (a b : A) :
    p.exchange (.grp a) (.grp b) (.grp (a+b)) *
      p.exchange (.grp b) (.grp a) (.grp (a+b)) = 1 := by
  simp [exchange,add_comm b a,IsSymmetricBicharacter.symm (χ:=χ) b a,
    ← Units.val_mul,p.pairing_sq]

theorem mixed_monodromy (a : A) :
    p.exchange (.grp a) .duality .duality * p.exchange .duality (.grp a) .duality =
      (χ a a : ℂ) := by
  simp only [exchange,← pow_two,← Units.val_pow_eq_pow_val,p.diagonal]

theorem duality_monodromy (a : A) :
    p.exchange .duality .duality (.grp a) * p.exchange .duality .duality (.grp a) =
      p.α ^ 2 * (χ a a : ℂ) := by
  rw [exchange,← pow_two,div_pow,← Units.val_pow_eq_pow_val,p.diagonal,
    div_eq_mul_inv,← Units.val_inv_eq_inv_val,p.pairing_inv]

theorem twistTable_balanced (s : TwistSign) (a b c : Label A) (h : allowed a b c) :
    p.twistTable s c = (p.exchange a b c * p.exchange b a c) *
      (p.twistTable s a * p.twistTable s b) := by
  cases a <;> cases b <;> cases c <;> simp [allowed] at h <;> subst_vars
  · rw [p.group_monodromy,one_mul]
    simp [twistTable,p.diagonal_mul]
  · rename_i a
    rw [p.mixed_monodromy,twistTable,← mul_assoc,← pow_two,p.diagonal_sq,one_mul]
  · rename_i a
    rw [mul_comm (p.exchange ..),p.mixed_monodromy,mul_comm (p.twistTable ..),
      twistTable,← mul_assoc,← pow_two,p.diagonal_sq,one_mul]
  · rw [p.duality_monodromy,twistTable,twistTable,← pow_two,div_pow,s.property]
    field_simp [p.α_ne_zero]

omit [IsParameterPair χ τ] in
theorem twistTable_dual (s : TwistSign) (a b : Label A) (h : allowed a b (.grp 0)) :
    p.twistTable s a = p.twistTable s b := by
  cases a <;> cases b <;> simp [allowed] at h ⊢
  rename_i a b
  rw [add_left_cancel (h.trans (p.exponent a).symm)]

end BraidingParameter

namespace NormalBasis
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {C : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C] [BraidedCategory C]
    (P : NormalBasis A C)

/-- Every balancing already has the same twists on the group sector. -/
theorem group_twist (t : BraidingTwist C) (a : A) :
    P.basis.twist t (.grp a) = P.χ a a := by
  have m := P.basis.balanced_twist P.generates t (.grp a) .duality .duality
    (by simp [allowed])
  rw [P.rSymbol,P.parameter.mixed_monodromy,← mul_assoc] at m
  have w := mul_right_cancel₀ (P.basis.twist_ne_zero P.generates t .duality)
    (m.symm.trans (one_mul _).symm)
  exact mul_left_cancel₀ (Units.ne_zero (P.χ a a))
    (w.trans (by rw [← pow_two,P.parameter.diagonal_sq]))

def sign (t : BraidingTwist C) : TwistSign :=
  ⟨P.basis.twist t .duality * P.parameter.α,by
    have h := P.basis.balanced_twist P.generates t .duality .duality (.grp 0)
      (by simp [allowed])
    rw [P.rSymbol,P.parameter.duality_monodromy,P.group_twist,map_zero_left (χ:=P.χ),
      Units.val_one,mul_one,← pow_two] at h
    rw [mul_pow,mul_comm,h]⟩

theorem twists (t : BraidingTwist C) :
    P.basis.twist t = P.parameter.twistTable (P.sign t) := by
  funext a
  cases a
  · exact P.group_twist _ _
  · exact (mul_div_cancel_right₀ _ P.parameter.α_ne_zero).symm

theorem existsUnique_ribbon (s : TwistSign) :
    ∃! r : RibbonStructure C, P.basis.twist r.toBraidingTwist = P.parameter.twistTable s :=
  P.basis.existsUnique_ribbon P.generates P.unitIso (P.parameter.twistTable_ne_zero s)
    (by unfold Realization.Balanced; rw [P.rSymbol]; exact P.parameter.twistTable_balanced s)
    (P.parameter.twistTable_dual s)

/-- Both signs occur, with no additional ribbon choices. -/
def ribbonEquiv : RibbonStructure C ≃ TwistSign where
  toFun r := P.sign r.toBraidingTwist
  invFun s := (P.existsUnique_ribbon s).choose
  left_inv r := (P.existsUnique_ribbon _).unique
    (P.existsUnique_ribbon _).choose_spec.1 (P.twists r.toBraidingTwist)
  right_inv s := Subtype.ext (show
    P.basis.twist (P.existsUnique_ribbon s).choose.toBraidingTwist .duality * P.parameter.α =
      s.val by
    rw [(P.existsUnique_ribbon s).choose_spec.1,BraidingParameter.twistTable,
      div_mul_cancel₀ _ P.parameter.α_ne_zero])

include P in
theorem card_ribbons : Nat.card (RibbonStructure C) = 2 :=
  (Nat.card_congr P.ribbonEquiv).trans card_twistSign

include P in
/-- In these categories every balancing respects duality. -/
theorem isRibbon (t : BraidingTwist C) : t.IsRibbon :=
  P.basis.isRibbon_of_vacuum P.generates P.unitIso t
    (by rw [P.twists]; exact P.parameter.twistTable_dual _)

end NormalBasis
end CatLib.TambaraYamagami

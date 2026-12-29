/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:10:50 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Twists
public import CatLib.Modular.MugerCriterion

/-! # Transparent objects of a braided Tambara–Yamagami category

A group label is transparent precisely in the kernel of the diagonal
character. The duality object is transparent precisely in the symmetric
case. A nondegenerate example therefore requires a group of order at
most two. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.NormalBasis
open CategoryTheory IsSymmetricBicharacter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {C : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C] [BraidedCategory C]
    (P : NormalBasis A C)

/-- The transparent group labels are exactly the kernel of the diagonal. -/
theorem group_transparent_iff (a : A) :
    braidedCentralizer (⊤ : ObjectProperty C) (P.basis.X (.grp a)) ↔ P.χ a a = 1 := by
  rw [P.basis.transparent_iff P.generates,P.rSymbol]
  constructor
  · intro h
    exact Units.ext ((P.parameter.mixed_monodromy a).symm.trans
      (h .duality .duality (by simp [allowed])))
  · intro h b c w
    cases b <;> cases c <;> simp [allowed] at w <;> subst_vars
    · exact P.parameter.group_monodromy _ _
    · rw [P.parameter.mixed_monodromy,h,Units.val_one]

theorem duality_transparent_iff :
    braidedCentralizer (⊤ : ObjectProperty C) (P.basis.X .duality) ↔
      (∀ a, P.χ a a = 1) ∧ P.parameter.α ^ 2 = 1 := by
  rw [P.basis.transparent_iff P.generates,P.rSymbol]
  constructor
  · intro h
    constructor
    · intro a
      have e := h (.grp a) .duality (by simp [allowed])
      rw [mul_comm,P.parameter.mixed_monodromy] at e
      exact Units.ext e
    · have e := h .duality (.grp 0) (by simp [allowed])
      rwa [P.parameter.duality_monodromy,map_zero_left (χ:=P.χ),Units.val_one,mul_one] at e
  · rintro ⟨h,e⟩ b c w
    cases b <;> cases c <;> simp [allowed] at w
    · rw [mul_comm,P.parameter.mixed_monodromy,h,Units.val_one]
    · rw [P.parameter.duality_monodromy,h,Units.val_one,mul_one,e]

theorem symmetric_iff :
    (∀ X Y : C, Centralizes X Y) ↔ (∀ a, P.χ a a = 1) ∧ P.parameter.α ^ 2 = 1 := by
  refine ⟨fun h => P.duality_transparent_iff.mp (fun Y _ => h _ Y),fun h X Y => ?_⟩
  have tr : braidedCentralizer (⊤ : ObjectProperty C) X := by
    apply (P.basis.centralizes_all_iff P.generates X).mpr
    rintro (a | _)
    · exact ((P.group_transparent_iff a).mpr (h.1 a) X trivial).symm
    · exact (P.duality_transparent_iff.mpr h X trivial).symm
  exact tr Y trivial

include P in
theorem card_le_two_of_nondegenerate (nd : IsMugerNondegenerate C) : Fintype.card A ≤ 2 := by
  have ker (a : A) (h : P.χ a a = 1) : a = 0 := by
    let e := P.basis.classes P.generates
    have tr : braidedCentralizer (⊤ : ObjectProperty C) (e (.grp a)).rep :=
      (braidedCentralizer (⊤ : ObjectProperty C)).prop_of_mono
        (P.basis.repIso P.generates (.grp a)).hom ((P.group_transparent_iff a).mpr h)
    have u : e (.grp 0) = fusionUnitClass ℂ :=
      SimpleClass.eq_of_iso ((P.basis.repIso P.generates (.grp 0)) ≪≫
        P.unitIso.symm ≪≫ (fusionUnitClassRepIso ℂ).symm)
    have v := unitClass_of_isSumOfTensorUnits ℂ (e (.grp a)) (le_of_eq nd _ tr)
    exact Label.grp.inj (e.injective (v.trans u.symm))
  let d : A → TwistSign := fun a => ⟨P.χ a a,P.parameter.diagonal_sq a⟩
  have inj : Function.Injective d := by
    intro x y h
    have same : P.χ x x = P.χ y y := Units.ext (congrArg Subtype.val h)
    have z := ker (x+y) (by rw [P.parameter.diagonal_mul,same,P.parameter.pairing_sq])
    exact add_right_cancel (z.trans (P.parameter.exponent y).symm)
  let := Nat.finite_of_card_ne_zero (card_twistSign.trans_ne (by decide))
  rw [← Nat.card_eq_fintype_card,← card_twistSign]
  exact Nat.card_le_card_of_injective d inj

include P in
theorem degenerate (h : 2 < Fintype.card A) : ¬ IsMugerNondegenerate C :=
  fun nd => h.not_ge (P.card_le_two_of_nondegenerate nd)

include P in
theorem not_modular (h : 2 < Fintype.card A) (r : RibbonStructure C) : ¬ r.IsModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact r.isModular_iff_isMugerNondegenerate.not.mpr (P.degenerate h)

end CatLib.TambaraYamagami.NormalBasis

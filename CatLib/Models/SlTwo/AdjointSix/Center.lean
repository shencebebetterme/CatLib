/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:37:12 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Classification
public import CatLib.FusionCategory.FSymbol.Balancing
public import CatLib.Modular.MugerCriterion

/-! # Transparent simples in the level-six even rule

The two noninvertibles have nontrivial twists and occur in their own
squares. The sign object exchanges them, with twist minus one.
Consequently precisely the two invertibles are transparent.
-/

@[expose] public section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)
include h

theorem transparent_iff (i : Label) :
    braidedCentralizer (⊤ : ObjectProperty C) (e i).rep ↔ i = 0 ∨ i = 1 := by
  obtain ⟨P⟩ := frame e h
  let r := (uniqueRibbon e h).default
  let t (j) := twistScalar ℂ r (e j)
  have bal (j k : Label) (w : allows i j k) :
      t k = P.R.rSymbol i j k * P.R.rSymbol j i k * (t i * t j) := by
    apply P.R.balancing r.isRibbonTwist.1 t _ w
    intro l
    rw [P.labels]
    exact (twistScalar_smul_id ℂ r (e l)).symm
  obtain ⟨p,q,a,b⟩ : t 0 = 1 ∧ t 1 = -1 ∧ t 2 ^ 2 = -1 ∧ t 3 = -t 2 := twists e h r
  have nz (j) : t j ≠ 0 := (Vafa.twistUnit ℂ r (e j)).ne_zero
  rw [← show P.R.X i = (e i).rep from congrFun P.labels i,P.R.transparent_iff P.gen]
  constructor
  · intro u
    by_contra w
    have e₀ : i = 2 ∨ i = 3 := (by decide : ∀ j : Label, ¬(j = 0 ∨ j = 1) →
      j = 2 ∨ j = 3) _ w
    have v : allows i i i := by rcases e₀ with rfl|rfl <;> decide
    have y := bal i i v
    rw [u i i v,one_mul,← sq] at y
    have z : t i ^ 2 = -1 := by
      rcases e₀ with rfl|rfl
      · exact a
      · rw [b,neg_sq,a]
    have l := y.trans z
    rw [l] at z
    norm_num at z
  · intro u j k w
    apply mul_right_cancel₀ (mul_ne_zero (nz i) (nz j))
    rw [← bal j k w,one_mul]
    rcases u with rfl|rfl
    · rw [p,one_mul,(unit_left _ _).mp w]
    · rw [q,(toggle_left _ _).mp w]
      fin_cases k <;> norm_num [toggle,p,q,b]

theorem degenerate : ¬ IsMugerNondegenerate C := by
  intro nd
  have u := unitClass_of_isSumOfTensorUnits ℂ (e 1)
    (le_of_eq nd _ ((transparent_iff e h 1).mpr (.inr rfl)))
  exact (by decide : (1 : Label) ≠ 0)
    (e.injective (u.trans (laws.simple_labels ℂ e h).1.symm))

theorem not_modular (r : RibbonStructure C) : ¬ r.IsModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact r.isModular_iff_isMugerNondegenerate.not.mpr (degenerate e h)

end CatLib.RankFour.AdjointSix

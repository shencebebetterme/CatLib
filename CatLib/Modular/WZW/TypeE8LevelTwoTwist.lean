/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:02:59 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8TwistShift
public import CatLib.Modular.WZW.TypeE8Induction
public import CatLib.Modular.WZW.TypeE8Linkage
public import CatLib.Modular.WZW.AdjointPhase

/-! # The gap in the twists at level two in E₈

The three labels have Casimirs 0, 60 and 96. Consequently their twists
are powers 0, 30 and 16 of the primitive 32nd root. None is the square
of the adjoint twist, whose exponent is 28.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
local notation "L" => Weight E₈ 2
local notation "D" => adjoint (k := 2) le_rfl

theorem level_two_labels (a : L) :
    a = Weight.vacuum E₈ 2 ∨ a = (D) ∨ a.val = Pi.single 0 1 := by
  have le := a.property
  rw [level_eq] at le
  by_cases h : a.val 0 = 1
  · right
    right
    ext i
    change Fin 8 at i
    fin_cases i <;> simp <;> omega
  by_cases h' : a.val 7 = 1
  · right
    left
    apply Subtype.ext
    rw [adjoint_val]
    ext i
    change Fin 8 at i
    fin_cases i <;> simp <;> omega
  left
  apply Subtype.ext
  ext i
  change a.val i = 0
  change Fin 8 at i
  fin_cases i <;> simp <;> omega

theorem level_two_casimir (a : L) :
    a.casimir = 0 ∨ a.casimir = 60 ∨ a.casimir = 96 := by
  have h : (D).casimir = 60 := by
    rw [Weight.adjoint_casimir _ rfl,show E₈.dualCoxeter = 30 by decide]
    norm_num
  rcases level_two_labels a with e|e|e
  · exact Or.inl (e.symm ▸ Weight.casimir_vacuum E₈ 2)
  · exact Or.inr (Or.inl (e.symm ▸ h))
  have d : a.degree = (D).degree + eps 23 := by
    unfold Weight.degree
    rw [e,adjoint_val]
    decide +kernel
  have p : position (D).val 23 = 17 := by
    rw [adjoint_val]
    decide +kernel
  right
  right
  rw [casimir_shift _ _ _ d,h,p]
  norm_num

private theorem twist_power (a : L) (n : ℕ) (h : a.casimir = 2*(n : ℝ)) :
    a.twist = v 2 ^ n := by
  rw [Weight.twist,h,v,← Complex.exp_nat_mul,shiftedLevel]
  congr 1
  push_cast
  ring

theorem level_two_twist_gap (a : L) : a.twist ≠ (D).twist * (D).twist := by
  have p : IsPrimitiveRoot (v 2) 32 := by
    have e : E₈.shiftedLevel 2 = 32 := by decide
    exact e ▸ v_primitive 2
  have h : (D).twist = v 2 ^ 30 := by
    apply twist_power
    rw [Weight.adjoint_casimir _ rfl,show E₈.dualCoxeter = 30 by decide]
  rw [h,← pow_add,show 30+30 = (32+28:ℕ) by decide,pow_add,p.pow_eq_one,one_mul]
  intro e
  rcases level_two_casimir a with c|c|c
  · rw [twist_power a 0 (by simpa)] at e
    exact absurd (p.pow_inj (by decide) (by decide) e) (by decide)
  · rw [twist_power a 30 (by norm_num; exact c)] at e
    exact absurd (p.pow_inj (by decide) (by decide) e) (by decide)
  · rw [twist_power a 48 (by norm_num; exact c),show 48 = (32+16:ℕ) by decide,
      pow_add,p.pow_eq_one,one_mul] at e
    exact absurd (p.pow_inj (by decide) (by decide) e) (by decide)

end CatLib.WZW.TypeE8

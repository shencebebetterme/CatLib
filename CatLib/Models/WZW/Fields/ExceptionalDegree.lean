/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:33:38 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeFFour
public import CatLib.Models.WZW.Fields.TypeE8Five
public import CatLib.Models.WZW.Fields.SmallDegree

/-! # The exceptional degrees in the small-field table -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1700000

open SlTwo (realField)
open Real

theorem sqrt_degree {n : ℕ} (h : ¬ IsSquare n) :
    Module.finrank ℚ ℚ⟮(√(n:ℝ) : ℂ)⟯ = 2 := by
  let x := (√(n : ℝ) : ℂ)
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (n : ℚ)
  have monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have eq : Polynomial.aeval x f = 0 := by
    simp only [f,map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,sub_eq_zero]
    unfold x
    rw [← Complex.ofReal_pow,sq_sqrt (by positivity),Complex.ofReal_natCast,map_natCast]
  have integral : IsIntegral ℚ x := ⟨f,monic,eq⟩
  have le := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x eq) monic.ne_zero
  rw [show f.natDegree = 2 from Polynomial.natDegree_X_pow_sub_C ..,
    ← adjoin.finrank integral] at le
  have pos : 0 < Module.finrank ℚ ℚ⟮x⟯ := by
    rw [adjoin.finrank integral]; exact minpoly.natDegree_pos integral
  have ne : Module.finrank ℚ ℚ⟮x⟯ ≠ 1 := by
    intro e
    obtain ⟨q,hq⟩ := mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp e)
    exact irrational_sqrt_natCast_iff.mpr h ⟨q,by exact_mod_cast (show (q:ℂ) = (√(n:ℝ) : ℂ) from hq)⟩
  change Module.finrank ℚ ℚ⟮x⟯ = 2
  omega

namespace TypeF

private theorem fixed_five (σ : ℂ ≃+* ℂ) (h : σ (zeta 26) = zeta 26 ^ 5) :
    FixesField ℚ⟮generator⟯ σ := by
  change ℚ⟮generator⟯ ≤ fixedBy σ
  refine adjoin_simple_le_iff.mpr ?_
  change σ generator = generator
  let q := v 4
  have tr : 2*generator*q^3 = q^5+q-q^6-1 := trace_eq
  have neg : q^13 = -1 := half_period
  have e := congrArg σ tr
  change σ q = q ^ 5 at h
  simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,map_one,h] at e
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (pow_ne_zero 15 (v_ne_zero 4)))
  change σ generator * (2*q^15) = generator * (2*q^15)
  linear_combination e - q^12*tr + (-q^17+q^12+q^5-1)*neg

theorem degree_four : Module.finrank ℚ ℚ⟮generator⟯ = 3 := by
  let := SimpleClass.fintype ℂ (W F₄ 4)
  have rg : ℚ⟮generator⟯ ≤ realField 26 := level_four.2.symm.le.trans
    (field_bounds.2.2.trans real_upper)
  let s : Finset (Fin 26) := {1,5,21,25}
  have r : Module.finrank ℚ ℚ⟮generator⟯ * s.card = Nat.totient 26 := by
    refine subfield_degree (by decide) (rg.trans (real_le_cyclotomic _)) s
      (by unfold s; decide +kernel) ?_
    intro σ i c g
    constructor
    · intro fix
      have p := preserves σ (k := 4) (e := i.val) g
        (fun a => fix _ (level_four.2.le ((simple_le_iff _).mp le_rfl a)))
      have check : ∀ j : Fin 26, j.val.Coprime 26 → Preserves 26 j.val → j ∈ s := by
        unfold s Preserves; decide +kernel
      exact check i c p
    intro hi
    refine fixes_signed (by decide) rg fixed_five σ g ?_
    have check : ∀ j ∈ s, j.val = 1 ∨ j.val+1 = 26 ∨ j.val = 5 ∨ j.val+5 = 26 := by
      unfold s; decide +kernel
    exact check i hi
  rw [show s.card = 4 by unfold s; decide +kernel,show Nat.totient 26 = 12 by decide +kernel] at r
  omega

end TypeF

theorem TypeE8.degree_five : Module.finrank ℚ ℚ⟮TypeE8.generator⟯ = 6 := by
  let := SimpleClass.fintype ℂ (W E₈ 5)
  let K := realField 5 ⊔ realField 7
  let s : Finset (Fin 35) := {1,6,29,34}
  have le : K ≤ cyclotomic 35 := TypeE8.level_five_sup.2.2.symm.le.trans
    ((TypeE8.real_upper (k := 5)).trans (real_le_cyclotomic _))
  have r : Module.finrank ℚ K * s.card = Nat.totient 35 := by
    refine subfield_degree (by decide) le s (by unfold s; decide +kernel) ?_
    intro σ i c g
    unfold K
    rw [fixes_sup,fixes_real_iff (by decide : 1 < 5) (by decide : 0 < 35) (by decide) σ g,
      fixes_real_iff (by decide : 1 < 7) (by decide : 0 < 35) (by decide) σ g]
    have check : ∀ j : Fin 35, ((j.val%5=1 ∨ j.val%5+1=5) ∧
        (j.val%7=1 ∨ j.val%7+1=7)) ↔ j ∈ s := by unfold s; decide +kernel
    exact check i
  rw [show s.card = 4 by unfold s; decide +kernel,show Nat.totient 35 = 24 by decide +kernel] at r
  rw [TypeE8.generator_field]
  change Module.finrank ℚ K = 6
  omega

end CatLib.WZW

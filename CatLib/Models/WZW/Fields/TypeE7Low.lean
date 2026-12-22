/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:22:02 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE7Fields
public import CatLib.Models.WZW.Fields.TypeGException
public import CatLib.Models.WZW.Fields.Traces

/-! # The 56-dimensional label at the first three levels -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "κ" => E₇.shiftedLevel k
local notation "N" => 2*E₇.shiftedLevel k
local notation "X" => vector hk
open Real

theorem vector_one : (vector (k := 1) le_rfl).qdim = 1 := by
  rw [vector_qdim]
  change qint 19 10 + (qint 19 18 + qint 19 28) = 1
  rw [qint_reflect (by decide) (b := 9) (by decide),
    qint_reflect (by decide) (a := 18) (b := 1) (by decide),
    qint_one (by decide),qint_shift (by decide) (a := 28) (b := 9) (by decide)]
  ring

theorem vector_two : (vector (k := 2) (by decide)).qdim = √2 * (1+√5)/2 := by
  have r : qint 20 2 = 2*cos (π/20) := by
    have h := qint_difference (by decide : 1 < 20) 0
    simpa [qint] using h
  rw [vector_qdim]
  change qint 20 10 + (qint 20 18 + qint 20 28) = _
  rw [qint_reflect (by decide) (a := 18) (b := 2) (by decide),r,
    qint_shift (by decide) (a := 28) (b := 8) (by decide)]
  have a := qint_difference (by decide : 1 < 20) 8
  norm_num at a
  rw [show qint 20 10 + (2*cos (π/20) + -qint 20 8) =
      2*(cos (9*π/20)+cos (π/20)) by linear_combination a,
    cos_add_cos,show (9*π/20+π/20)/2 = π/4 by ring,
    show (9*π/20-π/20)/2 = π/5 by ring,cos_pi_div_four,cos_pi_div_five]
  ring

theorem vector_three : (vector (k := 3) (by decide)).qdim =
    (TypeG.vector (k := 3) (by decide)).qdim := by
  rw [vector_qdim]
  change qint 21 10 + (qint 21 18 + qint 21 28) = _
  rw [qint_reflect (by decide) (b := 11) (by decide),
    qint_reflect (by decide) (a := 18) (b := 3) (by decide),
    qint_three (by decide), qint_shift (by decide) (a := 28) (b := 7) (by decide)]
  have a := qint_difference (by decide : 1 < 21) 9
  have b := qint_difference (by decide : 1 < 21) 7
  norm_num at a b
  norm_num only [Nat.cast_ofNat]
  rw [show qint 21 11 + (1+2*cos (2*π/21)+ -qint 21 7) =
      1+(2*cos (10*π/21)+2*cos (8*π/21)+2*cos (2*π/21)) by linear_combination a+b]
  apply Complex.ofReal_injective
  rw [TypeG.vector_sum]
  have tr (j : ℕ) : TypeG.v 3 ^ j + (TypeG.v 3 ^ j)⁻¹ =
      ((2*cos ((2*j : ℕ)*(π/21)) : ℝ) : ℂ) := by
    have p := cos_trace 21 (2*j)
    rw [pow_mul,zeta_multiple 2 _ (by decide)] at p
    exact p
  have t := tr 1
  rw [pow_one] at t
  rw [tr 5,tr 4,t]
  norm_num [← mul_div_assoc]

theorem level_three [Fintype (SimpleClass (W .E₇ 3))] :
    (fusionBasedRingData (C := W .E₇ 3) ℂ).globalFPField = ℚ⟮(√21 : ℂ)⟯ ∧
    (fusionBasedRingData (C := W .E₇ 3) ℂ).simpleFPField = ℚ⟮(√21 : ℂ)⟯ := by
  obtain ⟨g,s⟩ := generates (k := 3) (by decide)
  rw [g,s,vector_three]
  let x := (TypeG.vector (k := 3) (by decide)).qdim
  have e := TypeG.sqrt_field (show 0 < x from Weight.qdim_pos _) 2 3 21
    (by decide) (by decide) (by simpa using TypeG.level_three_square)
  norm_num at e
  have h : (2*(x : ℂ)-3)^2 = 21 := by exact_mod_cast TypeG.level_three_square
  refine ⟨?_,e⟩
  rw [← e]
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ _) _)
  refine adjoin_simple_le_iff.mpr ?_
  have m := mem_adjoin_simple_self ℚ ((x : ℂ)^2)
  have r : ((x : ℂ)^2 - 3)/3 = x := by linear_combination h/12
  have l := IntermediateField.div_mem _ (sub_mem m (by norm_num : (3 : ℂ) ∈ ℚ⟮(x : ℂ)^2⟯))
    (show (3 : ℂ) ∈ ℚ⟮(x : ℂ)^2⟯ by norm_num)
  rwa [r] at l

end CatLib.WZW.TypeE7

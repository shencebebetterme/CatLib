/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:13:00 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeE8Exceptions
public import CatLib.Models.SlTwo.Fields.Verlinde

/-! # The degree-six generator at E₈ level five -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {k : ℕ} (hk : 2 ≤ k)
local notation "N" => E₈.shiftedLevel k
local notation "X" => adjoint hk
set_option maxRecDepth 6000
open Real
open SlTwo (realField)

def generator : ℂ := ((cos (2*π/35) + cos (12*π/35) : ℝ) : ℂ)

private theorem cubic : (2*cos (π/7))^3 = (2*cos (π/7))^2 + 2*(2*cos (π/7)) - 1 := by
  have s := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π/7) (by linarith [pi_pos])
  have h := sin_pi_sub (3*(π/7))
  rw [show π-3*(π/7) = 2*(2*(π/7)) by ring,sin_two_mul,sin_two_mul,cos_two_mul,sin_three_mul] at h
  apply mul_left_cancel₀ s.ne'
  linear_combination h - 4*sin (π/7)*sin_sq_add_cos_sq (π/7)

private theorem recover (K : IntermediateField ℚ ℂ) {x y : ℂ}
    (hx : x^2 = x+1) (hy : y^3 = y^2+2*y-1) (m : x*y ∈ K) : x ∈ K ∧ y ∈ K := by
  let t := x*y
  have e : t^3-2*t+1 = (t^2+2*t-2)*x := by
    unfold t
    linear_combination x^3*hy + (2*x*y-x-1)*hx
  have nz : t^2+2*t-2 ≠ 0 := by
    intro z
    rw [z,zero_mul] at e
    have v : t = 3/4 := by linear_combination (e-(t-2)*z)/4
    rw [v] at z
    norm_num at z
  have two : (2:ℂ) ∈ K := by norm_num
  have xm : x ∈ K := by
    have r := K.div_mem (add_mem (sub_mem (pow_mem m 3) (mul_mem two m)) (one_mem K))
      (sub_mem (add_mem (pow_mem m 2) (mul_mem two m)) two)
    rw [e,mul_div_cancel_left₀ _ nz] at r
    exact r
  have nx : x ≠ 0 := by intro z; simp [z] at hx
  exact ⟨xm,by simpa only [mul_div_cancel_left₀ _ nx] using K.div_mem m xm⟩

theorem generator_field : ℚ⟮generator⟯ = realField 5 ⊔ realField 7 := by
  let x : ℂ := 2*(cos (π/5) : ℂ)
  let y : ℂ := 2*(cos (π/7) : ℂ)
  have eq : x*y = 2*generator := by
    have h := two_mul_cos_mul_cos (π/5) (π/7)
    rw [show π/5 - π/7 = 2*π/35 by ring,show π/5+π/7 = 12*π/35 by ring] at h
    unfold x y generator
    rw [← h]; push_cast; ring
  have hx : x^2 = x+1 := by
    unfold x
    rw [cos_pi_div_five]
    push_cast
    have r : (√5 : ℂ)^2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    linear_combination r/4
  have hy : y^3 = y^2+2*y-1 := by unfold y; exact_mod_cast cubic
  have five : realField 5 = ℚ⟮(cos (π/5) : ℂ)⟯ := by
    rw [← show realField 10 = realField 5 from SlTwo.SU2.odd_level 3 (by decide)]
    unfold realField
    norm_num only [Nat.cast_ofNat]
    rw [show 2*π/10 = π/5 by ring]
  have seven : realField 7 = ℚ⟮(cos (π/7) : ℂ)⟯ := by
    rw [← show realField 14 = realField 7 from SlTwo.SU2.odd_level 5 (by decide)]
    unfold realField
    norm_num only [Nat.cast_ofNat]
    rw [show 2*π/14 = π/7 by ring]
  rw [five,seven]
  have cancel {K : IntermediateField ℚ ℂ} {z : ℂ} (m : 2*z ∈ K) : z ∈ K := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using
      K.div_mem m (show (2:ℂ) ∈ K by norm_num)
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    apply cancel
    rw [← eq]
    have a := adjoin_simple_le_iff.mp
      (le_sup_left : ℚ⟮(cos (π/5) : ℂ)⟯ ≤ ℚ⟮(cos (π/5) : ℂ)⟯ ⊔ ℚ⟮(cos (π/7) : ℂ)⟯)
    have b := adjoin_simple_le_iff.mp
      (le_sup_right : ℚ⟮(cos (π/7) : ℂ)⟯ ≤ ℚ⟮(cos (π/5) : ℂ)⟯ ⊔ ℚ⟮(cos (π/7) : ℂ)⟯)
    exact mul_mem (mul_mem (by norm_num) a) (mul_mem (by norm_num) b)
  obtain ⟨a,b⟩ := recover ℚ⟮generator⟯ hx hy (by
    rw [eq]; exact mul_mem (by norm_num) (mem_adjoin_simple_self ℚ _))
  exact sup_le (adjoin_simple_le_iff.mpr (cancel a)) (adjoin_simple_le_iff.mpr (cancel b))

theorem level_five [Fintype (SimpleClass (W .E₈ 5))] :
    (fusionBasedRingData (C := W .E₈ 5) ℂ).globalFPField = ℚ⟮generator⟯ ∧
    (fusionBasedRingData (C := W .E₈ 5) ℂ).simpleFPField = ℚ⟮generator⟯ ∧
    eigenvalueField E₈ 5 = ℚ⟮generator⟯ := by
  rw [generator_field]
  exact level_five_sup

end CatLib.WZW.TypeE8

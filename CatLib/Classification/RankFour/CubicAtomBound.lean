/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:13:48 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicFejer
public import CatLib.Classification.RankFour.CubicWeightPositivity
public import CatLib.Classification.RankFour.CubicCorrectedMass

/-! # The corrected atom bound in the cubic spherical cover -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- The corrected trace measure of the actual squared center twists
assigns at most 9/7 to one, for any rank-four cubic signed frame. -/
theorem cubic_actual_atom_bound {P : Parameters} (F : Parameters.CubicFrame P
    (fun i => positiveLiftDimension sd (e i))) (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ (adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i))))=3) :
    let K := adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))
    let z := centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd)
    ∃ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)),
      (∀ i (x : K),τ i x=σ i x) ∧
      let w (B : SimpleClass (Center (Cover sd))) := ∑ i,(τ i (cubicCorrectedWeight sd e F B)).re
      (∀ B,0≤w B) ∧ (∑ B,w B)=3 ∧
      (∑ B,if z B=1 then w B else 0)≤9/7 := by
  intro K z
  obtain ⟨N,hn,σ,τ,lifts,root,mom⟩ := cubic_uniform_moments sd e F hu degree
  let := hn
  refine ⟨σ,τ,lifts,?_⟩
  let w (B : SimpleClass (Center (Cover sd))) := ∑ i,(τ i (cubicCorrectedWeight sd e F B)).re
  have pos B : 0≤w B := cubic_trace_weight_nonneg sd e F hu B σ τ lifts
  have mass : ∑ B,w B=3 := by
    dsimp only [w]
    rw [Finset.sum_comm]
    simp only [←Complex.re_sum,←map_sum,cubic_corrected_mass,map_one,Complex.one_re]
    simp
  refine ⟨pos,mass,?_⟩
  let m : ℝ := Fintype.card (ZMod N)ˣ
  have mpos : 0<m := Nat.cast_pos.mpr Fintype.card_pos
  let v (j : SimpleClass (Center (Cover sd)) × (ZMod N)ˣ) := w j.1/m
  let y (j : SimpleClass (Center (Cover sd)) × (ZMod N)ˣ) := (z j.1)^(j.2:ZMod N).val
  have vm : ∑ j,v j=3 := by
    rw [Fintype.sum_prod_type]
    simp only [v,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simpa only [show (Fintype.card (ZMod N)ˣ:ℝ)=m from rfl,mul_div_cancel₀ _ mpos.ne'] using mass
  have moments (k : ℕ) (lo : 1≤k) (hi : k≤6) : ∑ j,v j*(y j^k).re=1 := by
    rw [Fintype.sum_prod_type]
    simp only [v,y,←Finset.mul_sum,div_mul_eq_mul_div,←Finset.sum_div]
    exact (div_eq_one_iff_eq mpos.ne').mpr (mom k lo hi)
  have hz (B) : ‖z B‖=1 := Complex.norm_eq_one_of_pow_eq_one (root B) (NeZero.ne N)
  have upper := cubic_circle_atom_bound v y (fun j => div_nonneg (pos j.1) mpos.le)
    (fun j => by simp [y,hz]) vm moments
  refine le_trans ?_ upper
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro B _
  change (if z B=1 then w B else 0)≤∑ u : (ZMod N)ˣ,if z B^(u:ZMod N).val=1 then w B/m else 0
  by_cases h : z B=1
  · simp only [h,ite_true,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change w B≤m*(w B/m)
    exact le_of_eq (by field_simp)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun u _ => by split <;> first | exact div_nonneg (pos B) mpos.le | exact le_rfl

end CatLib.RankFour

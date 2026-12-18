/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:34:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorDivisor

/-! # A uniform congruence combining central links and second indicators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
open IntrinsicSphericalization
namespace Perron

/-- Test a virtual row r - m l on all rays permitted by the link.
There is no bound on the common dimension factor e. -/
theorem link_indicator {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    {A B d e : ℕ} (pa : 0 < A) (pb : 0 < B) (pd : 0 < d) (pe : 0 < e)
    (ab : A ≠ B)
    (ex : f x = (A : ℝ) * d * Real.sqrt e) (ey : f y = (B : ℝ) * d * Real.sqrt e)
    (ev : pairEigenvalue x y = ((B : ℝ)*Real.sqrt e)^2)
    (m P : ℤ) (pp : 0 < P)
    (rows : ∀ r l : ℤ, 0 ≤ r → 0 ≤ l →
      (A*r+B*l : ℤ) ∣ d*(B*r-A*l : ℤ) → P ∣ (r-m*l)*(A*r+B*l : ℤ)) :
    P^2 ∣ (4*d^2*e*(A^2+B^2)^2*(1-m^2)^2 : ℤ) := by
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs,hp⟩ := positive_spherical_of_pseudoUnitary (pseudoUnitary_of_weaklyIntegral weak)
  have oy := (odd_support two odd pair y).mpr (.inr rfl)
  have rev : piece C 1 y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C 1 x by rw [pair]; simp),pair,Set.pair_comm]
  have diff : f x ≠ f y := by
    rw [ex,ey]
    intro eq
    have h := mul_right_cancel₀ (by positivity : Real.sqrt (e : ℝ) ≠ 0) eq
    have h' := mul_right_cancel₀ (by positivity : (d : ℝ) ≠ 0) h
    exact ab (by exact_mod_cast h')
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  obtain ⟨sy⟩ := odd_pair_selfDual two rev oy (Ne.symm diff)
  have nx : x ≠ fusionUnitClass ℂ := fun eq => odd (by rw [eq,(γ).degree_unit])
  have ny : y ≠ fusionUnitClass ℂ := fun eq => oy (by rw [eq,(γ).degree_unit])
  let h : ℂ := Real.sqrt e
  have hn : h ≠ 0 := by unfold h; exact_mod_cast (by positivity : Real.sqrt (e : ℝ) ≠ 0)
  have dn : (d : ℂ) ≠ 0 := by exact_mod_cast pd.ne'
  have pn : (P : ℂ) ≠ 0 := by exact_mod_cast pp.ne'
  have he : h^2 = (e : ℂ) := by
    unfold h
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have size : ∑ i : I, pivotalDimension ℂ p i.rep ^ 2 =
      2*(A^2+B^2 : ℂ)*d^2*h^2 := by
    have eq : (∑ i : I, pivotalDimension ℂ p i.rep ^ 2) =
        ((fusionGlobalFPDim (C := C) ℂ : ℝ) : ℂ) := by
      simp only [p.dimension_eq_fpDim_of_positive hp,fusionGlobalFPDim,Complex.ofReal_sum,Complex.ofReal_pow]
      exact sum_congr (by ext; simp) (fun i _ => rfl)
    rw [eq,pair_fp_mass two ne pair,ex,ey]
    unfold h
    push_cast
    ring
  have div := pair_indicator_divisor p hs nx ny m (P*d*h) (by
    intro i
    by_cases hit : R x i ≠ 0 ∨ R y i ≠ 0
    · have link := link_row two odd ne pair sd p hs hp pa pb pd (by positivity) ex ey ev i hit
      obtain ⟨b,hb⟩ := rows _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) link
      have ec := congrArg (fun z : ℤ => (z : ℂ)) hb
      rw [(pair_dimensions two ne pair p hp i (odd_row_support two odd pair p hs i hit).1).1,ex,ey]
      push_cast at ec ⊢
      convert isIntegral_intCast b using 1
      apply (div_eq_iff (mul_ne_zero (mul_ne_zero pn dn) hn)).mpr
      linear_combination (d : ℂ) * h * ec
    push Not at hit
    simp [hit.1,hit.2,isIntegral_zero])
  have sign (z : ℂ) (hz : z = 1 ∨ z = -1) : IsIntegral ℤ z ∧ z^2 = 1 := by
    rcases hz with rfl|rfl <;> norm_num [isIntegral_one]
  obtain ⟨iu,su⟩ := sign _ (secondIndicator_selfDual p x.rep sd)
  obtain ⟨iv,sv⟩ := sign _ (secondIndicator_selfDual p y.rep sy)
  rw [size] at div
  have prod := div.mul (iu.add ((isIntegral_intCast m).mul iv))
  rw [div_mul_eq_mul_div,mul_assoc _ (_ - _),mul_comm (_ - _) (_ + _),← sq_sub_sq,su,mul_pow (m : ℂ),sv,mul_one] at prod
  apply int_div_of_integral (by positivity)
  convert prod.pow 2 using 1
  push_cast
  rw [← he]
  field_simp
  ring

end Perron
end CatLib.Frobenius.Tower

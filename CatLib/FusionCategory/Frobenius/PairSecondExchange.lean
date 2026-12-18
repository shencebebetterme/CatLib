/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:26:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SecondExchange
public import CatLib.FusionCategory.Frobenius.PairSquare

/-! # A trace constraint on the complementary character of an odd pair -/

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

namespace Perron

theorem pair_second_exchange {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (sd : x.rep ≅ x.repᘁ) (sy : y.rep ≅ y.repᘁ)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : I, ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ)) :
    ∃ r t u v : ℤ, u ^ 2 = 1 ∧ v ^ 2 = 1 ∧
      (f x / f y) * r + t =
        (f y / Real.sqrt (pairEigenvalue x y)) * ((u : ℝ) - (f x / f y) * v) := by
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨χ,hx,hy,code⟩ := pair_character two odd ne pair sd
  obtain ⟨k,h⟩ := second_exchange p hs χ
  have oy := (odd_support two odd pair y).mpr (.inr rfl)
  have nx : x ≠ fusionUnitClass ℂ := fun e => odd (by rw [e,(γ).degree_unit])
  have ny : y ≠ fusionUnitClass ℂ := fun e => oy (by rw [e,(γ).degree_unit])
  have eq := h {x,y} (by simp [Ne.symm nx,Ne.symm ny]) (by
    intro j i hi hit a ha
    have touches : R x j ≠ 0 ∨ R y j ≠ 0 := by
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact .inl hit
      exact .inr hit
    by_contra off
    simp only [mem_insert,mem_singleton,not_or] at off
    exact ha ((odd_row_support two odd pair p hs j touches).1 a off.1 off.2))
  have size : (∑ i : I, pivotalDimension ℂ p i.rep ^ 2) =
      ((2 * (f x ^ 2 + f y ^ 2) : ℝ) : ℂ) := by
    rw [← pair_fp_mass two ne pair]
    simp only [p.dimension_eq_fpDim_of_positive hp,fusionGlobalFPDim,Complex.ofReal_sum,Complex.ofReal_pow]
    exact sum_congr (by ext; simp) (fun i _ => rfl)
  have sign (i : I) (e : i.rep ≅ i.repᘁ) :
      ∃ u : ℤ, u^2 = 1 ∧ secondIndicator p i.rep = (u : ℂ) := by
    rcases secondIndicator_selfDual p i.rep e with h|h
    · exact ⟨1,by decide,by simp [h]⟩
    exact ⟨-1,by decide,by simp [h]⟩
  obtain ⟨u,hu,su⟩ := sign x sd
  obtain ⟨v,hv,sv⟩ := sign y sy
  refine ⟨k x,k y,u,v,hu,hv,?_⟩
  rw [size] at eq
  simp only [sum_pair ne,hx,hy,code,su,sv,map_div₀,Complex.conj_ofReal,
    p.dimension_eq_fpDim_of_positive hp] at eq
  let a := Real.sqrt (pairEigenvalue x y)
  have pa : 0 < a := Real.sqrt_pos.mpr (eigenvalue_pos two odd ne pair sd)
  have ea : a^2 = pairEigenvalue x y := Real.sq_sqrt (eigenvalue_pos two odd ne pair sd).le
  have er : f x * k x + f y * k y = 2 * (f x^2 + f y^2) *
      (a / (2 * (1 + (f x/f y)^2) * a^2) * u +
       (-(f x/f y)*a) / (2 * (1 + (f x/f y)^2) * a^2) * v) := by
    apply Complex.ofReal_injective
    rw [ea]
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_neg,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat,f,a] using eq
  have py := pos y
  change _ = f y / a * _
  have norm : 2 * (f x^2 + f y^2) / (2 * (1 + (f x/f y)^2) * a^2) = (f y / a)^2 := by
    field_simp
    ring
  rw [show ∀ c b d e g : ℝ, c * (b/d*e + g/d*(v : ℝ)) = c/d * (b*e+g*v)
    from fun _ _ _ _ _ => by ring,norm] at er
  apply mul_left_cancel₀ py.ne'
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ py.ne',er]
  field_simp
  ring

end Perron
end CatLib.Frobenius.Tower

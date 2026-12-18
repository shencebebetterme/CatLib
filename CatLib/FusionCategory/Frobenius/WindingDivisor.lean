/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:48:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorDivisor
public import CatLib.FusionCategory.Center.WindingOne

/-! # Divisibility for all winding-one generalized indicators -/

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
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
local notation "rib" => ribbonCenterOfSpherical ℂ p hs
local notation "Z" => twistScalar ℂ (rib)
local notation "q" => generalizedIndicator p (rib) (centerBraidingTwist_induced p)

omit [Fintype I] in
theorem rotation_twist_integral (j : J) : IsIntegral ℤ (Z j) := by
  obtain ⟨m,hm,z⟩ := (twistScalar_isOfFinOrder ℂ (rib) j
    (Vafa.simpleTwist_isOfFinOrder ℂ _ j)).exists_pow_eq_one
  exact IsIntegral.of_pow hm (by rw [z]; exact isIntegral_one)

theorem winding_sum (r : I → ℤ) (b : J) (n : ℕ) :
    D * (∑ i, (r i : ℂ) * q b i.rep n 1) =
      ∑ j : J, (∑ i, (r i : ℂ) * R i j) * conj ((rib).sMatrix ℂ j b) * Z j ^ (n+1) := by
  let := FusionCategory.ofExisting ℂ (Center C)
  have eq (i : I) : q b i.rep n 1 =
      ∑ j : J, conj ((rib).sMatrix ℂ j b / D) * ((Z j)^(n+1) * (R i j : ℂ)) := by
    rw [centerWindingOneFormula p hs (rib) (centerBraidingTwist_induced p)]
    refine sum_congr rfl fun j _ => ?_
    rw [show (R i j) = Module.finrank ℂ (j.rep.1 ⟶ i.rep) from
      simple_hom_finrank_swap ℂ i.rep j.rep.1]
    rfl
  have realD : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
  have nz := sphericalGlobalDimension_ne_zero p hs
  simp_rw [eq]
  generalize D = G at nz realD ⊢
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_mul,map_div₀,realD]
  refine sum_congr rfl fun i _ => ?_
  field_simp

/-- Subtract a multiple of the degree-one trace. The rows with
θ^n = λ do not enter the common divisor calculation. -/
theorem winding_difference (r : I → ℤ) (b : J) (n : ℕ) (a t : ℂ) (ht : IsIntegral ℤ t)
    (div : ∀ j : J, Z j ^ n ≠ t → IsIntegral ℤ
      ((∑ i, (r i : ℂ) * R i j) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ ((D * (∑ i, (r i : ℂ) * q b i.rep n 1) -
      t * (D * (∑ i, (r i : ℂ) * q b i.rep 0 1))) / a) := by
  let := FusionCategory.ofExisting ℂ (Center C)
  rw [winding_sum,winding_sum,mul_sum,← sum_sub_distrib,sum_div]
  apply IsIntegral.sum
  intro j _
  rw [pow_succ,zero_add,pow_one]
  by_cases e : Z j ^ n = t
  · rw [e,← mul_assoc,mul_comm _ t,mul_assoc,sub_self,zero_div]
    exact isIntegral_zero
  have link := grothendieck_character_isIntegral (hopfLinkCharacter (rib) j)
    (GrothendieckRing.of (fusionDualClass ℂ b).rep)
  rw [hopfLinkCharacter_simple,sMatrix_dual_right,
    centerDimension_eq_pivotalDimension p (rib) (centerBraidingTwist_induced p)] at link
  have ne : pivotalDimension ℂ p j.rep.1 ≠ 0 := by
    rw [← centerDimension_eq_pivotalDimension p (rib) (centerBraidingTwist_induced p)]
    exact ribbonDimension_ne_zero (rib) j
  have z := rotation_twist_integral p hs j
  convert (((div j e).mul link).mul z).mul ((z.pow n).sub ht) using 1
  by_cases az : a = 0
  · simp [az]
  field_simp

/-- The same common divisor works at every central source and degree. -/
theorem winding_divisor (r : I → ℤ) (b : J) (n : ℕ) (a : ℂ)
    (div : ∀ j : J, IsIntegral ℤ
      ((∑ i, (r i : ℂ) * R i j) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ (D * (∑ i, (r i : ℂ) * q b i.rep n 1) / a) := by
  simpa only [zero_mul,sub_zero] using
    winding_difference p hs r b n a 0 isIntegral_zero (fun j _ => div j)

end CatLib.Frobenius.Tower

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:31:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairClassLink

/-! # Divisibility of second indicators for virtual objects -/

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
local notation "Z" => twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs)

include hs in
/-- A common algebraic divisor of the weighted induction coefficients
divides the global dimension times the virtual second indicator. -/
theorem indicator_divisor (r : I → ℤ) (zero : r (fusionUnitClass ℂ) = 0) (a : ℂ)
    (div : ∀ j : J, IsIntegral ℤ
      ((∑ i, (r i : ℂ) * R i j) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ (D * (∑ i, (r i : ℂ) * secondIndicator p i.rep) / a) := by
  have eq (i : I) : D * ((r i : ℂ) * secondIndicator p i.rep) =
      ∑ j : J, (r i : ℂ) * ((R i j : ℂ) * pivotalDimension ℂ p j.rep.1 * Z j ^ 2) := by
    by_cases e : i = fusionUnitClass ℂ
    · simp [e,zero]
    rw [← mul_sum,(induction_moments p hs i e).second,mul_left_comm]
  rw [mul_sum]
  simp_rw [eq]
  rw [sum_comm,sum_div]
  apply IsIntegral.sum
  intro j _
  have hi : IsIntegral ℤ (Z j) := by
    obtain ⟨m,hm,z⟩ := (twistScalar_isOfFinOrder ℂ (ribbonCenterOfSpherical ℂ p hs) j
      (Vafa.simpleTwist_isOfFinOrder ℂ _ j)).exists_pow_eq_one
    exact IsIntegral.of_pow hm (by rw [z]; exact isIntegral_one)
  convert (div j).mul (hi.pow 2) using 1
  simp only [sum_mul,sum_div]
  exact sum_congr rfl fun _ _ => by ring

include hs in
theorem pair_indicator_divisor {x y : I} (nx : x ≠ fusionUnitClass ℂ) (ny : y ≠ fusionUnitClass ℂ)
    (m : ℤ) (a : ℂ)
    (div : ∀ j : J, IsIntegral ℤ
      (((R x j : ℂ) - m * R y j) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ (D * (secondIndicator p x.rep - m * secondIndicator p y.rep) / a) := by
  let r : I → ℤ := Pi.single x 1 - m • Pi.single y 1
  have ev (f : I → ℂ) : ∑ i, (r i : ℂ)*f i = f x - m * f y := by
    simp [r,Pi.single_apply,sub_mul,mul_ite,ite_mul,sum_sub_distrib]
  have h := indicator_divisor p hs r (by simp [r,Ne.symm nx,Ne.symm ny]) a
    (fun j => by rw [ev (fun i => (R i j : ℂ))]; exact div j)
  rwa [ev (fun i => secondIndicator p i.rep)] at h

end CatLib.Frobenius.Tower

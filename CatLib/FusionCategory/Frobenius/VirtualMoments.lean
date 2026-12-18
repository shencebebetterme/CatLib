/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:06:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorPrime

/-! # Twist moments on virtual objects -/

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

theorem virtual_moments (r : I → ℤ) (zero : r (fusionUnitClass ℂ) = 0) :
    TwistMoments (fun j : J => (inductionEntry r j : ℂ) * pivotalDimension ℂ p j.rep.1)
      (Z) D (∑ i, (r i : ℂ) * pivotalDimension ℂ p i.rep)
      (∑ i, (r i : ℂ) * secondIndicator p i.rep) := by
  let w (i : I) (j : J) := (R i j : ℂ) * pivotalDimension ℂ p j.rep.1
  have mul (f : J → ℂ) :
      (∑ j, ((inductionEntry r j : ℂ) * pivotalDimension ℂ p j.rep.1) * f j) =
        ∑ i, (r i : ℂ) * ∑ j, w i j * f j := by
    simp only [inductionEntry,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      w,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  refine ⟨sphericalGlobalDimension_ne_zero p hs,fun j =>
    twistScalar_isOfFinOrder ℂ (rib) j (Vafa.simpleTwist_isOfFinOrder ℂ _ j),
    fun j => by rw [map_mul,map_intCast,sphericalDimension_real p hs],?_,?_,?_⟩
  · have e := mul (fun _ => 1)
    simp only [mul_one] at e
    rw [e,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases ne : i = fusionUnitClass ℂ
    · simp [ne,zero]
    rw [show ∑ j, w i j = _ from (induction_moments p hs i ne).mass,mul_left_comm]
  · rw [mul]
    apply sum_eq_zero
    intro i _
    by_cases ne : i = fusionUnitClass ℂ
    · simp [ne,zero]
    rw [show ∑ j, w i j * Z j = 0 from (induction_moments p hs i ne).first,mul_zero]
  rw [mul (fun j => Z j ^ 2),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases ne : i = fusionUnitClass ℂ
  · simp [ne,zero]
  rw [show ∑ j, w i j * Z j ^ 2 = _ from (induction_moments p hs i ne).second,mul_left_comm]

end CatLib.Frobenius.Tower

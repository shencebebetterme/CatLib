/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:28:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicExtension
public import CatLib.FusionCategory.Frobenius.NonNaturalNorm

/-! # Reduction to generators with a Galois orbit of non-dyadic length -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
open DeligneExchange

def MovingNormTest : Prop :=
  ∀ z : ℂ, DyadicMotion z → DegreeTwoNormTest z

theorem moving_multiple (test : MovingNormTest) : SelfDualMultiple 784 := by
  intro C _ _ s i self
  rw [show ((784 : ℕ) : ℂ) = 49 * 16 by norm_num,mul_assoc]
  by_cases motion : DyadicMotion (squaredNormOfIso ℂ (s i))
  · exact (show IsIntegral ℤ (49 : ℂ) by exact_mod_cast (isIntegral_natCast (B := ℂ) 49)).mul
      (sixteen_mul_selfDual_norm s i.rep (s i) self (test _ motion))
  by_cases z : squaredNormOfIso ℂ (s i) = 0
  · rw [z,div_zero,mul_zero,mul_zero]
    exact isIntegral_zero
  obtain ⟨A,c,f,t,j,⟨e⟩,move,b,int,eq⟩ := cubic_extension s i self motion z
  have v := sixteen_mul_selfDual_norm t j.rep (t j) e (test _ move)
  rw [mul_left_comm,← eq,mul_left_comm]
  exact int.mul v

theorem divisibility_of_movingNormTest (test : MovingNormTest)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  divisibility_of_selfDualMultiple (by decide : 0 < 784) (moving_multiple test) C

theorem movingNormTest_iff : MovingNormTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C :=
  ⟨fun h C _ _ => divisibility_of_movingNormTest h C,
    fun all z _ => (degree_two_generator_test_iff.mpr all).at_norm z⟩

end CatLib.Frobenius

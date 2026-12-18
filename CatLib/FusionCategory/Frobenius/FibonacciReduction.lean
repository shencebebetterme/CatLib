/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:25:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PersistentTest
public import CatLib.FusionCategory.Frobenius.FibonacciPath
public import CatLib.FusionCategory.Frobenius.MovingNorm

/-! # Combining the cubic and Fibonacci reductions at uniform cost -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct Tower
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
attribute [local instance] fusionProductCategory Abelian.hasFiniteBiproducts
local notation "F" => Fibonacci.Category
local notation "φ" => (fusionFPDim ℂ Fibonacci.tauLine : ℂ)
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]

theorem tau_moved : ∃ ρ : ℂ ≃ₐ[ℚ] ℂ, ρ (φ^2) ≠ φ^2 := by
  by_contra! fixed
  obtain ⟨m,hm⟩ := integer_of_fixed_complex
    (((isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) (B := ℂ)).mpr
      (fusionFPDim_isIntegral ℂ Fibonacci.tauLine)).pow 2) fixed
  change (m : ℂ) = φ ^ 2 at hm
  have eq : (m : ℝ) = fusionFPDim ℂ Fibonacci.tauLine ^ 2 := by exact_mod_cast hm
  have pos : 0 ≤ m := by exact_mod_cast (show (0:ℝ) ≤ m by rw [eq]; exact sq_nonneg _)
  apply tau_nonintegral (n := 1) (by decide) m.toNat
  rw [Nat.cast_one,one_mul,← hm]
  exact_mod_cast (Int.toNat_of_nonneg pos).symm

theorem tau_fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : (σ^2) (φ^2) = φ^2 := by
  have poly : φ ^ 2 = 1 + φ := by exact_mod_cast Fibonacci.tau_square
  have other := congrArg σ poly
  rw [map_pow,map_add,map_one] at other
  have eq : (σ φ - φ) * (σ φ + φ - 1) = 0 := by linear_combination other - poly
  rw [map_pow,pow_two σ,AlgEquiv.mul_apply]
  rcases mul_eq_zero.mp eq with h|h
  · rw [sub_eq_zero.mp h,sub_eq_zero.mp h]
  have e : σ φ = 1 - φ := by linear_combination h
  rw [e,map_sub,map_one,e,sub_sub_cancel]

theorem moving_tau {z : ℂ} (motion : DyadicMotion z) : DyadicMotion (z * φ^2) := by
  have stationary : ¬ DyadicMotion (φ^2) := by
    rintro ⟨σ,h⟩
    exact h 1 (tau_fixed σ)
  have nz : φ ^ 2 ≠ 0 := fun h => tau_nonintegral (n := 1) (by decide) 0 (by simp [h])
  rw [mul_comm]
  exact motion.mul_of_left stationary nz

def FibonacciTest : Prop :=
  ∀ z : ℂ, DyadicMotion z → PersistentTest (φ^2) z

theorem eighty_moving (test : FibonacciTest)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (self : i.rep ≅ i.repᘁ)
    (motion : DyadicMotion (squaredNormOfIso ℂ (s i))) :
    IsIntegral ℤ (80 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  obtain ⟨A,c,f,fin,j,⟨e⟩,path,tail,norm,eq⟩ := fibonacci_path s i self
  have h := sixteen_mul_persistent e path tail (test _ (norm.symm ▸ moving_tau motion))
  rw [eq,← mul_assoc] at h
  norm_num at h
  exact h

theorem persistent_multiple (test : FibonacciTest) : SelfDualMultiple 3920 := by
  intro C _ _ s i self
  rw [show ((3920 : ℕ) : ℂ) = 49 * 80 by norm_num,mul_assoc]
  by_cases motion : DyadicMotion (squaredNormOfIso ℂ (s i))
  · exact (show IsIntegral ℤ (49 : ℂ) by exact_mod_cast (isIntegral_natCast (B := ℂ) 49)).mul
      (eighty_moving test s i self motion)
  by_cases z : squaredNormOfIso ℂ (s i) = 0
  · rw [z,div_zero,mul_zero,mul_zero]
    exact isIntegral_zero
  obtain ⟨A,c,f,t,j,⟨e⟩,move,b,int,eq⟩ := cubic_extension s i self motion z
  have v := eighty_moving test t j e move
  rw [mul_left_comm,← eq,mul_left_comm]
  exact int.mul v

theorem divisibility_of_fibonacci (test : FibonacciTest)
    (A : Type*) [Category* A] [FusionCategory ℂ A] : Divisibility A :=
  divisibility_of_selfDualMultiple (by decide : 0 < 3920) (persistent_multiple test) A

end CatLib.Frobenius.DeligneExchange

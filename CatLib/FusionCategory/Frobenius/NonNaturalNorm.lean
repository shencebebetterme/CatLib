/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:17:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciExtension
public import CatLib.FusionCategory.Frobenius.DegreeTwoGenerator

/-! # Removing all natural squared norms from the generator problem

First use the exchange construction to make a simple self-dual. If
its squared norm is natural, take the exterior product with the
Fibonacci simple. The two marked covers and passage to a generated
subcategory preserve the new squared norm. The fixed cost of 80
is independent of the initial Deligne power.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

def NonNaturalNormTest : Prop :=
  ∀ z : ℂ, (∀ n : ℕ, z ≠ n) → DegreeTwoNormTest z

namespace DeligneExchange
variable (test : NonNaturalNormTest) {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
include test

theorem eighty_mul_selfDual (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) (self : i.rep ≅ i.repᘁ) :
    IsIntegral ℤ (80 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  by_cases outside : ∀ n : ℕ, squaredNormOfIso ℂ (s i) ≠ n
  · have e := sixteen_mul_selfDual_norm s i.rep (s i) self (test _ outside)
    rw [show (80 : ℂ) = 5 * 16 by norm_num,mul_assoc]
    exact (show IsIntegral ℤ (5 : ℂ) by exact_mod_cast (isIntegral_natCast (B := ℂ) 5)).mul e
  push Not at outside
  obtain ⟨n,hn⟩ := outside
  by_cases z : n = 0
  · rw [hn,z,Nat.cast_zero,div_zero,mul_zero]
    exact isIntegral_zero
  obtain ⟨A,c,f,t,j,⟨e⟩,irr,eq⟩ := fibonacci_extension s i self (Nat.pos_of_ne_zero z) hn
  have v := sixteen_mul_selfDual_norm t j.rep (t j) e (test _ irr)
  rw [eq,← mul_assoc] at v
  norm_num at v
  exact v

theorem eighty_mul (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (i : SimpleClass C) :
    IsIntegral ℤ (80 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  by_cases h : Nonempty (i.rep ≅ i.repᘁ)
  · exact eighty_mul_selfDual test s i h.some
  obtain ⟨A,c,f,t,Y,sy,v,⟨e⟩,eq⟩ := realize_square C s i h
  let j := SimpleClass.of Y
  let a : j.rep ≅ Y := SimpleClass.repOfIso Y
  have r := eighty_mul_selfDual test t j (a ≪≫ e ≪≫ dualIso a)
  rw [squaredNormOfIso_congr ℂ a (t j) v,eq] at r
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [mul_pow,sq (80 : ℂ),mul_assoc]
  exact (show IsIntegral ℤ (80 : ℂ) by exact_mod_cast (isIntegral_natCast (B := ℂ) 80)).mul r

end DeligneExchange

theorem divisibility_of_nonNaturalNormTest (test : NonNaturalNormTest)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C := by
  apply divisibility_of_standard _ C
  intro E _ _ s X _ u
  let i := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s i) u]
  apply isIntegral_of_integral_natCast_mul_pow _ 80 (by decide)
  intro n hn
  obtain ⟨A,c,f,t,j,dim,norm⟩ := exists_deligne_power ℂ s i n hn
  have hc := DeligneExchange.eighty_mul test t j
  rw [dim,norm,← pow_mul,mul_comm n,pow_mul,← div_pow] at hc
  simpa using hc

theorem nonNaturalNormTest_iff : NonNaturalNormTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C :=
  ⟨fun h C _ _ => divisibility_of_nonNaturalNormTest h C,
    fun all z _ => (degree_two_generator_test_iff.mpr all).at_norm z⟩

end CatLib.Frobenius

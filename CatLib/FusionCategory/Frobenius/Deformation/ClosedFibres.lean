/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:29:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticDimension
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.PID

/-! # Finite residue fields of arithmetic models
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


theorem jacobson_int : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro p hp
  by_cases e : p = ⊥
  · subst p
    apply eq_bot_iff.mpr
    intro a ha
    change a = 0
    rcases Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp ha a) with t|t
    · exact mul_self_eq_zero.mp (by omega)
    · nlinarith [sq_nonneg a]
  have := hp.isMaximal_of_ne_bot e
  exact Ideal.jacobson_eq_self_of_isMaximal

theorem finite_field (K : Type*) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  have := jacobson_int
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  have : NeZero (ringChar K) := by
    refine ⟨fun z => ?_⟩
    have : CharP K 0 := z ▸ ringChar.charP K
    have := CharP.charP_to_charZero K
    exact Int.not_isField (isField_of_isIntegral_of_isField
      (FaithfulSMul.algebraMap_injective ℤ K) (Field.toIsField K))
  let := (ZMod.castHom (dvd_refl (ringChar K)) K).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

theorem finite_closed {R : Type*} [CommRing R] [Algebra.FiniteType ℤ R]
    (m : Ideal R) [m.IsMaximal] : Finite (R ⧸ m) := by
  let := Ideal.Quotient.field m
  exact finite_field (R ⧸ m)

end CatLib.Frobenius.Deformation

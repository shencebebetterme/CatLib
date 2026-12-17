/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:48:49 +08:00
-/
import CatLib.Modular.WZW.DividedPowers

/-! # Integral specialization, including different orders in the same root system -/

open CatLib QuantumGroup QuantumGroup.Lusztig WZW WZW.DynkinType
noncomputable section

example {k ι : Type*} [Field k] (D : Datum k ι) : Nontrivial (Specialized D) :=
  inferInstance

example (t : DynkinType) (k : ℕ) : HopfAlgebra ℂ (t.restricted k) := inferInstance

example (t : DynkinType) (k : ℕ) :
    Function.Bijective (HopfAlgebra.antipode ℂ (A := t.restricted k)) :=
  t.restricted_hasBijectiveAntipode k

example (t : DynkinType) (k : ℕ) (x : U (t.quantumDatum k)) :
    t.toRestrictedBialgHom k x = t.toRestricted k x := rfl

example (t : DynkinType) (k : ℕ) (x : U (t.quantumDatum k)) :
    HopfAlgebra.antipode ℂ (t.toRestricted k x) = t.toRestricted k (HopfAlgebra.antipode ℂ x) :=
  antipode_fromOrdinary _ _

example (t : DynkinType) (k : ℕ) (i : Fin t.rank) (s : Half) (m n : ℕ) :
    let D := t.quantumDatum k
    dp D s i m * dp D s i n = quantumChoose (D.param i) (m+n) m • dp D s i (m+n) :=
  dp_mul _ _ _ _ _

example : G₂.rootOrder 1 0 = 5 ∧ G₂.rootOrder 1 1 = 15 := by decide
example : F₄.rootOrder 2 0 = 11 ∧ F₄.rootOrder 2 3 = 22 := by decide
example : (A 1).rootOrder 2 0 = 4 := by decide

example : dp (G₂.quantumDatum 1) .pos 0 1 ^ 5 = 0 :=
  G₂.root_pow_eq_zero 1 .pos 0 5 (by decide)

example : quantumFactorial ((G₂.quantumDatum 1).param 1) 5 ≠ 0 :=
  mt (G₂.quantumFactorial_eq_zero_iff 1 1 5).mp (by decide)

example : G₂.toRestricted 1 (F (G₂.quantumDatum 1) 1 ^ 15) = 0 :=
  G₂.toRestricted_F_pow 1 1

#print axioms Lusztig.integral
#print axioms Lusztig.liftEquiv
#print axioms Lusztig.power_mul
#print axioms Lusztig.dp_mul
#print axioms Lusztig.dp_serre
#print axioms Lusztig.fromOrdinary
#print axioms Lusztig.fromOrdinaryBialgHom
#print axioms Lusztig.antipode_fromOrdinary
#print axioms Lusztig.specializedAugmentation
#print axioms Lusztig.coassociativity
#print axioms Lusztig.integralAntipode_bijective
#print axioms Lusztig.hopfAlgebra
#print axioms DynkinType.restricted_hasBijectiveAntipode
#print axioms DynkinType.quantumFactorial_eq_zero_iff
#print axioms DynkinType.dp_eq_quotient
#print axioms DynkinType.toRestricted_E_pow
#print axioms DynkinType.toRestricted_F_pow

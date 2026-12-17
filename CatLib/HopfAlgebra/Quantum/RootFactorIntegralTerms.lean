/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:18:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorFormalTerms

/-! # Integral terms of the simple-root intertwining identity

The ordinary and twisted coproducts use the same Laurent monomial
when the torus factor is on the right in the twisted term. The
coefficients of the root series themselves are Laurent polynomials
because each quantum integer occurs with its denominator as a factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open WeightModule.RootSeries TensorProduct Finset LaurentPolynomial
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "S" => Specialized D
local notation "L" => integral D ⊗[Coeff] integral D

/-- A Laurent polynomial for the coefficient at order `n`. -/
def integralCoefficient (d n : ℕ) : Coeff :=
  ∏ j ∈ range n, T ((d : ℤ) * j) *
    (T ((d : ℤ) * ((j+1 : ℕ) : ℤ)) - T ((d : ℤ) * -((j+1 : ℕ) : ℤ)))

theorem map_integralCoefficient (φ : Coeff →+* k) (h : ∀ a, φ (T a) = weight D.q a) (n : ℕ) :
    φ (integralCoefficient (D.d i) n) = coefficient D i n := by
  induction n with
  | zero => simp [integralCoefficient]
  | succ n ih =>
    rw [integralCoefficient, prod_range_succ, map_mul]
    rw [integralCoefficient] at ih
    rw [ih, map_mul, map_sub, map_local_weight φ D.q h, map_local_weight φ D.q h,
      map_local_weight φ D.q h, coefficient_succ]
    have hu : (D.param i : k) - (D.param i : k)⁻¹ ≠ 0 := sub_ne_zero.mpr (D.admissible i)
    rw [show D.q ^ D.d i = D.param i from rfl, weight_eq, weight_eq, weight_eq, zpow_natCast,
      quantumInteger, mul_right_comm _ (_ ^ n), mul_assoc _ (_ / _), div_mul_cancel₀ _ hu]
    ring

/-- Integral lifts of the terms on both sides of the identity. -/
def integralTerm (n : ℕ) : L :=
  integralCoefficient (D.d i) n • (power D .pos i n ⊗ₜ[Coeff] power D .neg i n)

def integralDelta (s : Half) (r t : ℕ) : L :=
  (T ((D.d i : ℤ) * (-(r : ℤ) * t)) : Coeff) • tensorTerm D s i r t

def integralTwist (s : Half) (r t : ℕ) : L :=
  (T ((D.d i : ℤ) * (-(r : ℤ) * t)) : Coeff) •
    match s with
    | .pos => power D .pos i r ⊗ₜ[Coeff] (power D .pos i t * torusInv D i ^ r)
    | .neg => (power D .neg i t * torus D i ^ r) ⊗ₜ[Coeff] power D .neg i r

theorem tensorMap_term (n : ℕ) :
    tensorMap D (integralTerm D i n) = genericTerm D i n := by
  rw [integralTerm, map_smul, tensorMap_tmul, ← IsScalarTower.algebraMap_smul Frac]
  erw [map_integralCoefficient (generic D) i _ generic_weight]
  rfl

theorem tensorMap_delta (s : Half) (r t : ℕ) :
    tensorMap D (integralDelta D i s r t) = genericDelta D i s r t := by
  rw [integralDelta, map_smul, ← IsScalarTower.algebraMap_smul Frac,
    map_local_weight _ _ generic_weight]
  cases s <;> rw [tensorTerm, tensorMap_tmul] <;> rfl

theorem tensorMap_twist (s : Half) (r t : ℕ) :
    tensorMap D (integralTwist D i s r t) = genericTwist D i s r t := by
  rw [integralTwist.eq_def, map_smul, ← IsScalarTower.algebraMap_smul Frac,
    map_local_weight _ _ generic_weight]
  cases s <;> rw [tensorMap_tmul] <;> rfl

/-- A single summand of the specialized divided-power coproduct. -/
def deltaTerm (s : Half) (r t : ℕ) : S ⊗[k] S :=
  weight (D.param i) (-(r : ℤ) * t) •
    match s with
    | .pos => dp D .pos i r ⊗ₜ[k] (specialize D (torus D i) ^ r * dp D .pos i t)
    | .neg => (specialize D (torusInv D i) ^ r * dp D .neg i t) ⊗ₜ[k] dp D .neg i r

/-- Replace each torus by its inverse and move it to the right. -/
def twistTerm (s : Half) (r t : ℕ) : S ⊗[k] S :=
  weight (D.param i) (-(r : ℤ) * t) •
    match s with
    | .pos => dp D .pos i r ⊗ₜ[k] (dp D .pos i t * specialize D (torusInv D i) ^ r)
    | .neg => (dp D .neg i t * specialize D (torus D i) ^ r) ⊗ₜ[k] dp D .neg i r

theorem specialize_term (n : ℕ) : specializeTensor D (integralTerm D i n) = term D i n := by
  rw [integralTerm, specializeTensor_smul, specializeTensor_tmul,
    map_integralCoefficient D i _ (eval_weight _)]
  rfl

theorem specialize_delta (s : Half) (r t : ℕ) :
    specializeTensor D (integralDelta D i s r t) = deltaTerm D i s r t := by
  rw [integralDelta, specializeTensor_smul, map_local_weight _ _ (eval_weight _)]
  cases s <;> simp only [tensorTerm, specializeTensor_tmul, map_mul, map_pow, deltaTerm] <;> rfl

theorem specialize_twist (s : Half) (r t : ℕ) :
    specializeTensor D (integralTwist D i s r t) = twistTerm D i s r t := by
  rw [integralTwist.eq_def, specializeTensor_smul, map_local_weight _ _ (eval_weight _)]
  cases s <;> simp only [specializeTensor_tmul, map_mul, map_pow, twistTerm] <;> rfl

theorem coproduct_eq_sum [CharZero k] (s : Half) (n : ℕ) :
    specializedCoproduct D (dp D s i n) =
      ∑ r ∈ range (n+1), deltaTerm D i s r (n-r) := by
  rw [specializedCoproduct_dp]
  refine sum_congr rfl fun r hr => ?_
  rw [← specialize_delta, integralDelta, specializeTensor_smul,
    map_local_weight _ _ (eval_weight _), Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hr))]
  rfl

/-- Twisted coproduct on the divided powers of a single root. -/
def twisted (s : Half) (i : ι) (n : ℕ) : S ⊗[k] S :=
  ∑ r ∈ range (n+1), twistTerm D i s r (n-r)

theorem twisted_pos (n : ℕ) :
    twisted D .pos i n =
      ∑ p ∈ antidiagonal n, weight (D.param i) (-(p.1 : ℤ) * p.2) •
        (dp D .pos i p.1 ⊗ₜ[k] (dp D .pos i p.2 * specialize D (torusInv D i) ^ p.1)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem twisted_neg (n : ℕ) :
    twisted D .neg i n =
      ∑ p ∈ antidiagonal n, weight (D.param i) (-(p.1 : ℤ) * p.2) •
        ((dp D .neg i p.1 * specialize D (torus D i) ^ p.2) ⊗ₜ[k] dp D .neg i p.2) := by
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun r _ => ?_
  simp only [twistTerm, Prod.swap, neg_mul, mul_comm (r : ℤ)]

end CatLib.QuantumGroup.Lusztig.RootFactor

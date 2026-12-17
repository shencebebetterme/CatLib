/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:18:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorFormalTerms
public import CatLib.HopfAlgebra.Quantum.RootFactorRaising
public import CatLib.HopfAlgebra.Quantum.RootFactorLowering
public import CatLib.HopfAlgebra.Quantum.DividedPowerPlane

/-! # The coefficient recurrence over the generic tensor square

The specialization of the integral form at the indeterminate maps to the
original generic algebra. Transporting the two generator recurrences
along this map puts them in the algebra where factorials are invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open TensorProduct Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "G" => generic D
local notation "V" => U (generic D)
local notation "R" => U (generic D) ⊗[Frac] U (generic D)
local notation "q₀" => Datum.param (generic D) i

private theorem eval_eq : eval v = algebraMap Coeff Frac := by
  apply RingHom.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, eval_weight, generic_weight,
      show LaurentPolynomial.C a = (a : Coeff) by simp,
      map_intCast, map_intCast]

private def genericVal :
    letI := Algebra.compHom V (eval v)
    integral G →ₐ[Coeff] V := by
  have hm (c : Coeff) := IsScalarTower.algebraMap_apply Coeff Frac V c
  letI := Algebra.compHom V (eval v)
  refine { (integral G).val.toRingHom with commutes' := ?_ }
  intro c
  change ((integral G).val) (algebraMap Coeff (integral G) c) = algebraMap Frac V (eval v c)
  rw [eval_eq]
  exact ((integral G).val.commutes c).trans (hm c)

private def toGeneric : Specialized G →ₐ[Frac] V :=
  liftEquiv G V (genericVal D)

private theorem toGeneric_specialize (x : integral G) :
    toGeneric D (specialize G x) = x.val := by
  let := (eval v).toAlgebra
  let := Algebra.compHom V (eval v)
  exact (AlgHom.liftEquiv_tmul (genericVal D) (1 : Frac) x).trans (one_smul _ _)

private def tensorEval := Algebra.TensorProduct.map (toGeneric D) (toGeneric D)

private theorem tensorEval_term (n : ℕ) :
    tensorEval D (term G i n) = genericTerm D i n := by
  rw [term, map_smul, tensorEval, Algebra.TensorProduct.map_tmul, dp, dp,
    toGeneric_specialize, toGeneric_specialize]
  rfl

/-- The summand of the generator coproduct carrying a torus element. -/
def weightedSlot : Half → R
  | .pos => E G i ⊗ₜ[Frac] K G i
  | .neg => Kinv G i ⊗ₜ[Frac] F G i

/-- The corresponding summand after inversion of the torus element. -/
def twistedSlot : Half → R
  | .pos => E G i ⊗ₜ[Frac] Kinv G i
  | .neg => K G i ⊗ₜ[Frac] F G i

/-- The summand common to the ordinary and twisted coproducts. -/
def fixedSlot : Half → R
  | .pos => 1 ⊗ₜ[Frac] E G i
  | .neg => F G i ⊗ₜ[Frac] 1

theorem generic_step (s : Half) (n : ℕ) :
    genericTerm D i n * weightedSlot D i s - twistedSlot D i s * genericTerm D i n =
      fixedSlot D i s * genericTerm D i (n+1) - genericTerm D i (n+1) * fixedSlot D i s := by
  have he (x y : Specialized G) : tensorEval D (x ⊗ₜ[Frac] y) =
      toGeneric D x ⊗ₜ[Frac] toGeneric D y := Algebra.TensorProduct.map_tmul _ _ _ _
  have hr (s : Half) : toGeneric D (dp G s i 1) = root D s i :=
    (toGeneric_specialize D _).trans (divided_one D s i)
  cases s with
  | pos =>
    have h := congrArg (tensorEval D) (raising_step G i n)
    simp only [map_sub, map_mul, tensorEval_term, he, map_one, hr, toGeneric_specialize] at h
    exact h
  | neg =>
    have h := congrArg (tensorEval D) (lowering_step G i n)
    simp only [map_sub, map_mul, tensorEval_term, he, map_one, hr, toGeneric_specialize] at h
    exact h

theorem weighted_plane (s : Half) :
    fixedSlot D i s * weightedSlot D i s =
      weight q₀ (-2) • (weightedSlot D i s * fixedSlot D i s) := by
  have h : weight q₀ (-2) = ((generic D).w i i)⁻¹ := by
    rw [Datum.w, (generic D).diag, weight_eq, zpow_neg, weight_eq]
  cases s <;> simp only [fixedSlot, weightedSlot, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, h]
  · rw [K_mul_E, tmul_smul, inv_smul_smul₀ ((generic D).w_ne_zero i i)]
  · rw [F_mul_Kinv, smul_tmul']

theorem twisted_plane (s : Half) :
    twistedSlot D i s * fixedSlot D i s =
      weight q₀ (-2) • (fixedSlot D i s * twistedSlot D i s) := by
  have h : weight q₀ (-2) = ((generic D).w i i)⁻¹ := by
    rw [Datum.w, (generic D).diag, weight_eq, zpow_neg, weight_eq]
  cases s <;> simp only [fixedSlot, twistedSlot, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, h]
  · rw [Kinv_mul_E, tmul_smul]
  · rw [K_mul_F, smul_tmul']

end CatLib.QuantumGroup.Lusztig.RootFactor

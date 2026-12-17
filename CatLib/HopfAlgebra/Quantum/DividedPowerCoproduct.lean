/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:50:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPower
public import CatLib.HopfAlgebra.Quantum.DividedPowerPlane
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The integral divided-power coproduct

In the generic quantum group the coproduct of a divided power is a sum
of tensor products of divided powers and torus elements with Laurent
monomial coefficients. Consequently the generic coproduct of every
element of the integral form belongs to the image of the integral tensor
product. This image formulation does not require any PBW freeness theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset LaurentPolynomial TensorProduct
open Algebra.TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "V" => U (generic D)

/-- The two tensor factors of a Laurent tensor are included in the generic algebra. -/
def tensorMap : (integral D ⊗[Coeff] integral D) →ₐ[Coeff] (V ⊗[Frac] V) :=
  Algebra.TensorProduct.lift
    (((includeLeft : V →ₐ[Frac] V ⊗[Frac] V).restrictScalars Coeff).comp (integral D).val)
    (((includeRight : V →ₐ[Frac] V ⊗[Frac] V).restrictScalars Coeff).comp (integral D).val)
    (fun x y => by
      change Commute (x.val ⊗ₜ[Frac] (1 : V)) ((1 : V) ⊗ₜ[Frac] y.val)
      simp [Commute, SemiconjBy, tmul_mul_tmul])

@[simp] theorem tensorMap_tmul (x y : integral D) :
    tensorMap D (x ⊗ₜ[Coeff] y) = x.val ⊗ₜ[Frac] y.val := by
  rw [tensorMap, lift_tmul]
  change (x.val ⊗ₜ[Frac] (1 : V)) * ((1 : V) ⊗ₜ[Frac] y.val) = _
  rw [tmul_mul_tmul, mul_one, one_mul]

private def first (s : Half) (i : ι) : V ⊗[Frac] V :=
  match s with
  | .pos => E (generic D) i ⊗ₜ[Frac] K (generic D) i
  | .neg => Kinv (generic D) i ⊗ₜ[Frac] F (generic D) i

private def second (s : Half) (i : ι) : V ⊗[Frac] V :=
  match s with
  | .pos => 1 ⊗ₜ[Frac] E (generic D) i
  | .neg => F (generic D) i ⊗ₜ[Frac] 1

private theorem plane_relation (s : Half) (i : ι) :
    second D s i * first D s i =
      weight ((generic D).param i) (-2) • (first D s i * second D s i) := by
  have h : weight ((generic D).param i) (-2) = ((generic D).w i i)⁻¹ := by
    rw [Datum.w, (generic D).diag, weight_eq, zpow_neg, weight_eq]
  cases s <;> simp only [first, second, tmul_mul_tmul, one_mul, mul_one, h]
  · rw [K_mul_E, tmul_smul, inv_smul_smul₀ ((generic D).w_ne_zero i i)]
  · rw [F_mul_Kinv, smul_tmul']

private theorem split_divided (s : Half) (i : ι) (n : ℕ) :
    coproduct (generic D) (divided D s i n) =
      dividedSum ((generic D).param i) (first D s i) (second D s i) n := by
  let u := (generic D).param i
  have e (x : V ⊗[Frac] V) (r : ℕ) : quantumFactorial u r • normalizedPower u x r = x^r :=
    smul_inv_smul₀ (factorial_ne_zero (D.pos i) _) _
  have h : coproduct (generic D) (root D s i) = first D s i + second D s i := by
    cases s <;> simp [root, E, F, delta, first, second, add_comm]
  rw [divided, map_smul, map_pow, h,
    QuantumPlane.pow_eq_dividedSum _ _ _ (plane_relation D s i) (e _) (e _)]
  exact inv_smul_smul₀ (factorial_ne_zero (D.pos i) _) _

/-- The positive and negative coproducts in normal order. In the negative
case the summation index counts the divided power in the right slot. -/
def tensorTerm (s : Half) (i : ι) (r t : ℕ) : integral D ⊗[Coeff] integral D :=
  match s with
  | .pos => power D .pos i r ⊗ₜ[Coeff] (torus D i ^ r * power D .pos i t)
  | .neg => (torusInv D i ^ r * power D .neg i t) ⊗ₜ[Coeff] power D .neg i r

private theorem tensorMap_term (s : Half) (i : ι) (r t : ℕ) :
    tensorMap D (tensorTerm D s i r t) =
      normalizedPower ((generic D).param i) (first D s i) r *
        normalizedPower ((generic D).param i) (second D s i) t := by
  cases s <;> simp only [tensorTerm, tensorMap_tmul, Subalgebra.coe_mul, Subalgebra.coe_pow,
    first, second, normalizedPower, tmul_pow, one_pow, smul_mul_assoc, mul_smul_comm,
    tmul_mul_tmul, mul_one]
  · rw [smul_comm, ← tmul_smul, smul_tmul', ← mul_smul_comm]
    rfl
  · rw [← tmul_smul, smul_tmul', ← mul_smul_comm]
    rfl

/-- Laurent-coefficient coproduct formula before specializing. -/
def deltaPower (s : Half) (i : ι) (n : ℕ) : integral D ⊗[Coeff] integral D :=
  ∑ r ∈ range (n+1), (T (D.d i * (-(r : ℤ) * ((n : ℤ)-r))) : Coeff) •
    tensorTerm D s i r (n-r)

theorem tensorMap_deltaPower (s : Half) (i : ι) (n : ℕ) :
    tensorMap D (deltaPower D s i n) = coproduct (generic D) (divided D s i n) := by
  rw [split_divided, dividedSum, deltaPower, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul, tensorMap_term, ← IsScalarTower.algebraMap_smul Frac,
    map_local_weight _ _ generic_weight]
  rfl

/-- Integral stability under the generic coproduct, on the whole form. -/
theorem coproduct_integral (x : integral D) :
    coproduct (generic D) x.val ∈ (tensorMap D).range := by
  obtain ⟨x,hx⟩ := x
  change coproduct (generic D) x ∈ (tensorMap D).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨s,i,n,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨_, tensorMap_deltaPower D s i n⟩
    · exact ⟨_, (tensorMap_tmul D (torus D i) (torus D i)).trans
        (coproduct_gen (generic D) (.K i)).symm⟩
    · exact ⟨_, (tensorMap_tmul D (torusInv D i) (torusInv D i)).trans
        (coproduct_gen (generic D) (.Kinv i)).symm⟩
  | algebraMap a =>
    exact ⟨_, ((tensorMap D).commutes a).trans
      (((coproduct (generic D)).restrictScalars Coeff).commutes a).symm⟩
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (tensorMap D).range.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact (tensorMap D).range.mul_mem hx hy

end CatLib.QuantumGroup.Lusztig

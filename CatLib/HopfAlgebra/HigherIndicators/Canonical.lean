/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:55:59 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Regular
public import CatLib.HopfAlgebra.Exponent.Determinant.Drinfeld
public import CatLib.HopfAlgebra.Exponent.Dimension

/-! # Module exponents and the canonical tensor trace formula -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open HopfExponent.Det

def action : End k (V ⊗[k] D) := pair π (L) (T)

def moduleExponent : ℕ := orderOf (action k π)

variable (H V) in
def contract : V ⊗[k] D ≃ₗ[k] (H →ₗ[k] V) :=
  (TensorProduct.comm k V (D)).trans <|
    (TensorProduct.congr (WithConv.linearEquiv k _) (LinearEquiv.refl k V)).trans
      (dualTensorHomEquiv k H V)

theorem canonical_power (n : ℕ) (x : H) : eval k H x ((T)^n) = (P) n x := by
  have e : convEquiv k H (T) = toConv LinearMap.id :=
    WithConv.ext (LinearMap.ext fun y => by rw [convEquiv_apply,eval_canonical]; rfl)
  rw [← convEquiv_apply,map_pow,e]
  rfl

theorem contract_pair (z : H ⊗[k] D) (v : V) (p : D) {x : H} {ι : Type*}
    (r : Coalgebra.Repr k x ι) :
    contract k H V (pair π (L) z (v ⊗ₜ[k] p)) x =
    ∑ i ∈ r.index, p.ofConv (r.right i) • π (eval k H (r.left i) z) v := by
  induction z with
  | add z w hz hw =>
    simp only [map_add,LinearMap.add_apply,hz,hw,smul_add,Finset.sum_add_distrib]
  | tmul a b =>
    rw [pair_tmul,TensorProduct.map_tmul]
    change (b * p).ofConv x • π a v = _
    rw [r.convMul_apply,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_tmul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]

theorem contract_unit (z : H ⊗[k] D) (v : V) (x : H) :
    contract k H V (pair π (L) z (v ⊗ₜ[k] 1)) x = π (eval k H x z) v := by
  induction z with
  | add z w hz hw => simp only [map_add,LinearMap.add_apply,hz,hw]
  | tmul a b =>
    rw [pair_tmul,TensorProduct.map_tmul,eval_tmul,map_smul,LinearMap.smul_apply]
    change (b * 1).ofConv x • π a v = _
    rw [mul_one]

/-- KSZ Proposition 3.1, at each test degree. -/
theorem exponent_test (n : ℕ) :
    moduleExponent k π ∣ n ↔ ∀ x : H, π ((P) n x) = π ((P) 0 x) := by
  rw [moduleExponent,orderOf_dvd_iff_pow_eq_one,action,← map_pow]
  have one : pair π (L) ((T)^0) = 1 := by rw [pow_zero,map_one]
  rw [← one]
  constructor
  · intro h x
    ext v
    rw [← canonical_power,← canonical_power,← contract_unit,← contract_unit,h]
  · intro h
    apply TensorProduct.ext'
    intro v p
    apply (contract k H V).injective
    ext x
    rw [contract_pair k π _ _ _ (ℛ k x),contract_pair k π _ _ _ (ℛ k x)]
    simp only [canonical_power,h]

variable [CharZero k] [IsSemisimpleRing H]

theorem moduleExponent_dvd : moduleExponent k π ∣ HopfExponent.exponent k H := by
  rw [exponent_test]
  have e := (HopfExponent.period_iff k H (antipode_sq_eq_one k H) _).mpr dvd_rfl
  exact fun x => congrArg π (DFunLike.congr_fun e x)

theorem regular_exponent :
    moduleExponent k (Algebra.lmul k H) = HopfExponent.exponent k H := by
  refine Nat.dvd_antisymm (moduleExponent_dvd k _) ?_
  rw [← HopfExponent.period_iff k H (antipode_sq_eq_one k H)]
  ext x
  have w := (exponent_test k (Algebra.lmul k H) _).mp dvd_rfl x
  change (P) (moduleExponent k (Algebra.lmul k H)) x = (P) 0 x
  simpa [Algebra.lmul] using DFunLike.congr_fun w 1

variable [FiniteDimensional k V]

def character : D := toConv (LinearMap.trace k V ∘ₗ π.toLinearMap)

def indicator (n : ℕ) : k := (character k π).ofConv ((P) n (I₀))

theorem trace_pair (z : H ⊗[k] D) :
    LinearMap.trace k _ (pair π (L) z) = ((N) : k) * (character k π).ofConv (eval k H (I₀) z) := by
  induction z with
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add,mul_add]
  | tmul a b =>
    rw [pair_tmul,LinearMap.trace_tensorProduct',eval_tmul,map_smul,smul_eq_mul]
    change LinearMap.trace k V (π a) * LinearMap.trace k (D) (LinearMap.mulLeft k b) =
      _ * (_ * LinearMap.trace k V (π a))
    rw [dual_trace]
    ring

/-- KSZ Proposition 3.2. -/
theorem second (n : ℕ) :
    LinearMap.trace k _ (action k π ^ n) = ((N) : k) * indicator k π n := by
  rw [action,← map_pow,trace_pair,canonical_power,indicator]

end CatLib.HigherIndicator

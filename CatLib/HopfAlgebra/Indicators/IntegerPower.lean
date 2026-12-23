/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:28:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Power
public import CatLib.HopfAlgebra.Radford.Antipode
public import CatLib.HopfAlgebra.IntegralPairingNakayama

/-! # Integral formulas for positive, zero and negative Hopf indicators -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open Coalgebra HopfAlgebra WithConv IntegralPairing RadfordBiproduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
local notation "S" => antipode k (A := H)
local notation "Δ" => comul (R := k) (A := H)
local notation "J" => idConvUnit k H
local notation "ε₀" => Bialgebra.counitAlgHom k H

/-- Convolution powers of the identity with arbitrary integer exponents. -/
def integerPower (n : ℤ) : Module.End k H := ((J ^ n).val).ofConv

theorem integerPower_nat (n : ℕ) : integerPower k H n = power k H n := by
  rw [integerPower,zpow_natCast,show (J ^ n).val = (J).val ^ n from map_pow (Units.coeHom _) _ _]
  rfl

theorem integerPower_succ (n : ℤ) {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    integerPower k H (n+1) x =
      ∑ i ∈ r.index, integerPower k H n (r.left i) * r.right i := by
  rw [integerPower,zpow_add,zpow_one,Units.val_mul,r.convMul_apply]
  rfl

def reversePower : ℕ → Module.End k H
  | 0 => power k H 0
  | n+1 => LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
      (reversePower n).rTensor H ∘ₗ Δ

theorem reversePower_succ (n : ℕ) {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    reversePower k H (n+1) x =
      ∑ i ∈ r.index, r.right i * reversePower k H n (r.left i) := by
  rw [reversePower,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,← r.eq,
    map_sum,map_sum,map_sum]
  rfl

theorem integerPower_neg (n : ℕ) (x : H) :
    integerPower k H (-(n : ℤ)) x = reversePower k H n (S x) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,neg_zero,integerPower,zpow_zero]
    change algebraMap k H (counit (R := k) x) = algebraMap k H (counit (R := k) (S x))
    rw [counit_antipode]
  | succ n ih =>
    rw [reversePower_succ k H n (antipodeRepr k H (ℛ k x)),integerPower,Nat.cast_succ,
      neg_add_rev,zpow_add,zpow_neg,zpow_one,Units.val_mul,(ℛ k x).convMul_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (S ((ℛ k x).left i) * ·) (ih _)

/-- The Kashina–Montgomery–Ng indicator in Shimizu's integer convention. -/
def kmn (n : ℤ) : k := LinearMap.trace k H (S ∘ₗ integerPower k H (n-1))

theorem kmn_succ (n : ℕ) : kmn k H (n+1) = traceIndicator k H n := by
  rw [kmn,add_sub_cancel_right,integerPower_nat]
  rfl

theorem kmn_zero : kmn k H 0 = LinearMap.trace k H (S ^ 2) := by
  rw [kmn,zero_sub,integerPower,zpow_neg,zpow_one,pow_two]
  rfl

def rightWind (a : H →ₐ[k] k) : H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ a.toLinearMap.lTensor H ∘ₗ Δ

theorem rightWind_apply (a : H →ₐ[k] k) {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    rightWind k H a x = ∑ i ∈ r.index, a (r.right i) • r.left i := by
  simp [rightWind,← r.eq]

theorem rightWind_comul (a : H →ₐ[k] k) (x : H) :
    Δ (rightWind k H a x) = (rightWind k H a).lTensor H (Δ x) := by
  let u := (TensorProduct.rid k H).toLinearMap ∘ₗ a.toLinearMap.lTensor H
  have e : Δ ∘ₗ u = u.lTensor H ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
      (Δ).rTensor H := by
    refine TensorProduct.ext' fun b c => ?_
    simp [u]
    generalize Δ b = t
    induction t with
    | tmul y z => simp
    | add y z hy hz => simp only [TensorProduct.add_tmul,map_add,hy,hz,smul_add]
  change (Δ ∘ₗ u) (Δ x) = (u ∘ₗ Δ).lTensor H (Δ x)
  rw [e]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,coassoc_apply,
    LinearMap.lTensor_comp_apply]

variable [FiniteDimensional k H]
variable {t : H} {l : WithConv (H →ₗ[k] k)}
    (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H)) (hl : l ∈ leftIntegrals (dualCounit k H))
    (pair : l.ofConv t = 1)
include ht hl pair

theorem kmn_integral (n : ℤ) : kmn k H n = l.ofConv (integerPower k H n t) := by
  have e := trace_comp_antipode k H ht hl (ℛ k t) (integerPower k H (n-1))
  rw [pair,one_mul,← map_sum,← integerPower_succ,sub_add_cancel] at e
  exact (LinearMap.trace_mul_comm k S (integerPower k H (n-1))).trans e

/-- The right winding by the distinguished character takes a normalized
left integral to its image under the antipode. -/
theorem integral_winding {ι : Type*} (r : Coalgebra.Repr k t ι) :
    ∑ i ∈ r.index, distinguishedCharacter k H (r.right i) • r.left i = S t := by
  have e := integral_expansion k H hl ht r t
  have h (x : H) : t * x = distinguishedCharacter k H x • t :=
    mul_eq_integralCharacter_smul ε₀ (finrank_leftIntegrals k H) t ht x
  simpa only [h,map_smul,pair,one_smul,smul_eq_mul,mul_one] using e

/-- The closure of the backwards shift has one S²-twisted factor.
Nakayama transfers the twist to the right winding on the integral. -/
theorem kmn_negative (n : ℕ) {ι : Type*} (r : Coalgebra.Repr k t ι) :
    kmn k H (-((n+1 : ℕ) : ℤ)) =
      ∑ i ∈ r.index, l.ofConv (reversePower k H n (r.left i) * S (S (r.right i))) := by
  let a := distinguishedCharacter k H
  have h : rightWind k H a t = S t :=
    (rightWind_apply k H a r).trans (integral_winding k H ht hl pair r)
  let s : Coalgebra.Repr k (S t) ι :=
    { index := r.index
      left := r.left
      right i := rightWind k H a (r.right i)
      eq := by rw [← h,rightWind_comul,← r.eq,map_sum]; simp }
  rw [kmn_integral k H ht hl pair,integerPower_neg,reversePower_succ k H n s,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change l.ofConv (rightWind k H a (r.right i) * reversePower k H n (r.left i)) = _
  rw [nakayama k H hl (ℛ k (r.right i)),rightWind_apply k H a (ℛ k (r.right i)),
    Finset.sum_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul,a]

end CatLib.HopfIndicator

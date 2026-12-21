/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:49:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Interleave
public import CatLib.HopfAlgebra.Quantum.TwistHopfAlgebra

/-! # Transport of Sweedler powers across a twist

The mixed contraction sends x to ∑ d P(f x e) g for J = ∑ d ⊗ e and
J⁻¹ = ∑ f ⊗ g. The cocycle moves one coproduct across the contraction.
The remaining two coproducts interleave by convolution associativity.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open Coalgebra WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "Δ" => Bialgebra.comulAlgHom k H
open TensorLeg QuasiBialgebra
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "α" => Algebra.TensorProduct.assoc k k k H H H
local notation "ι" => (LinearMap.id : H →ₗ[k] H)

variable (P : H →ₗ[k] H) (B A : H ⊗[k] H)

def mixed : H →ₗ[k] H :=
  contractThree (ι) P (ι) ∘ₗ LinearMap.mulRight k (firstTwo B) ∘ₗ
    (lastTwo (k := k) (H := H)).toLinearMap ∘ₗ LinearMap.mulLeft k A ∘ₗ
    Algebra.TensorProduct.includeLeft.toLinearMap

theorem mixed_apply (x : H) :
    mixed P B A x = contractThree (ι) P (ι)
      (lastTwo (A * (x ⊗ₜ[k] 1)) * firstTwo B) := rfl

theorem mixed_tmul (d e f g x : H) :
    mixed P (d ⊗ₜ[k] e) (f ⊗ₜ[k] g) x = d * (P (f*x*e) * g) := by
  simp [mixed_apply,lastTwo,firstTwo,Algebra.TensorProduct.tmul_mul_tmul]

def step : H →ₗ[k] H :=
  contract P (ι) ∘ₗ LinearMap.mulRight k B ∘ₗ LinearMap.mulLeft k A ∘ₗ (Δ).toLinearMap

theorem step_apply (x : H) : step P B A x = contract P (ι) (A * (Δ) x * B) := rfl

theorem triple_pair (d : H) (z : T₂) :
    contractThree (ι) P (ι) (d ⊗ₜ[k] z) = d * contract P (ι) z := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy,mul_add]

theorem step_expand (y g : H) (W : T₂) :
    contractThree (ι) (step P B A) (ι) (lastTwo (y ⊗ₜ[k] g) * firstTwo W) =
    contractThree (ι) P (ι) (lastTwo (A * (Δ) y) *
      (TensorLeg.deltaLast (Δ) W * lastTwo B)) * g := by
  induction W with
  | add x z hx hz => simp only [map_add,add_mul,mul_add,hx,hz]
  | tmul d e =>
    change contractThree (ι) (step P B A) (ι)
      ((1 ⊗ₜ[k] (y ⊗ₜ[k] g)) * (d ⊗ₜ[k] (e ⊗ₜ[k] 1))) =
      contractThree (ι) P (ι) ((1 ⊗ₜ[k] (A * (Δ) y)) *
        ((d ⊗ₜ[k] (Δ) e) * (1 ⊗ₜ[k] B))) * g
    simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,contractThree_tmul,
      LinearMap.id_apply,step_apply,map_mul,triple_pair,mul_assoc]

theorem step_reorder (q r s t e : H) :
    contractThree (ι) P (ι)
      (lastTwo (A * (s ⊗ₜ[k] t)) * ((q ⊗ₜ[k] (r ⊗ₜ[k] e)) * firstTwo B)) =
      q * (mixed P B A (s*r) * t) * e := by
  induction A with
  | add x y hx hy => simp only [mixed_apply, map_add, add_mul,mul_add] at *; rw [hx,hy]
  | tmul f g =>
    induction B with
    | add x y hx hy => simp only [mixed_apply,map_add,add_mul,mul_add] at *; rw [hx,hy]
    | tmul d b =>
      rw [mixed_tmul]
      simp [lastTwo,firstTwo,Algebra.TensorProduct.tmul_mul_tmul,mul_assoc]

theorem step_reduce (n : ℕ) (h : mixed P B A = power k H (n+1)) (y : H) (W : T₂) :
    contractThree (ι) P (ι)
      (lastTwo (A * (Δ) y) * (TensorLeg.deltaFirst (Δ) W * firstTwo B)) =
      contract (power k H (n+2)) (ι) (W * (y ⊗ₜ[k] 1)) := by
  induction W with
  | add x z hx hz => simp only [map_add,add_mul,mul_add,hx,hz]
  | tmul d e =>
    change contractThree (ι) P (ι) (lastTwo (A * (Coalgebra.comul (R := k)) y) *
      ((α) (Coalgebra.comul (R := k) d ⊗ₜ[k] e) * firstTwo B)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,contract_tmul,
      interleave (ℛ k d) (ℛ k y),← (ℛ k d).eq,← (ℛ k y).eq]
    simp only [TensorProduct.sum_tmul,map_sum,Finset.sum_mul,Finset.mul_sum,
      Algebra.TensorProduct.assoc_tmul,step_reorder,h,LinearMap.id_apply]

theorem step_mix {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)
    (n : ℕ) (h : mixed P J.val A = power k H (n+1)) (W : T₂) :
    contractThree (ι) (step P J.val A) (ι) (lastTwo W * firstTwo J.val) =
    contract (power k H (n+2)) (ι) (J.val * W) := by
  induction W with
  | add x z hx hz => simp only [map_add,add_mul,mul_add,hx,hz]
  | tmul y g =>
    rw [step_expand,← cocycle_legs hJ,step_reduce P J.val A n h]
    generalize J.val = D
    induction D with
    | add x z hx hz => simp only [map_add,add_mul,hx,hz]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul,mul_assoc]


theorem mixed_id (x : H) :
    mixed (ι) B A x = contract (LinearMap.mulRight k x) (ι) (B * A) := by
  induction A with
  | add a b ha hb => simp only [mixed_apply,map_add,mul_add,add_mul] at *; rw [ha,hb]
  | tmul f g =>
    induction B with
    | add a b ha hb => simp only [mixed_apply,map_add,mul_add,add_mul] at *; rw [ha,hb]
    | tmul d e => simp [mixed_tmul,Algebra.TensorProduct.tmul_mul_tmul,mul_assoc]

variable {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

def twistedPower (n : ℕ) : H →ₗ[k] H :=
  letI := TwistedBy.hopfAlgebra hJ
  power k (TwistedBy J) n

theorem twistedPower_succ (n : ℕ) :
    twistedPower hJ (n+1) = step (twistedPower hJ n) J.val (J⁻¹).val := by
  let := TwistedBy.hopfAlgebra hJ
  unfold twistedPower power
  rw [pow_succ]
  rfl

theorem mixed_power (n : ℕ) :
    mixed (twistedPower hJ (n+1)) J.val (J⁻¹).val = power k H (n+1) := by
  induction n with
  | zero =>
    have e : twistedPower hJ 1 = (ι) := by
      let := TwistedBy.hopfAlgebra hJ
      exact power_one k (TwistedBy J)
    ext x
    rw [e,mixed_id,Units.mul_inv,power_one]
    change contract (LinearMap.mulRight k x) (ι) (1 ⊗ₜ[k] 1) = _
    simp
  | succ n ih =>
    ext x
    rw [twistedPower_succ hJ (n+1),mixed_apply,step_mix _ _ hJ n ih,← mul_assoc,
      Units.mul_inv,one_mul,contract_tmul,LinearMap.id_apply,mul_one]

end CatLib.HopfIndicator

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:50:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.MixedPower

/-! # Twist invariance of the higher indicators by cyclicity of trace -/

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

open TwistedBy
local notation "S" => antipode k (A := H)

def outside (a b : H) : H →ₗ[k] H := LinearMap.mulLeft k a ∘ₗ LinearMap.mulRight k b

theorem outside_apply (a b x : H) : outside (k := k) a b x = a * (x * b) := rfl

theorem mixed_trace (P : H →ₗ[k] H) (B A : T₂) :
    LinearMap.trace k H (outside (rightAction 1 A) (leftAction 1 B) ∘ₗ (S) ∘ₗ P) =
    LinearMap.trace k H ((S) ∘ₗ mixed P B A) := by
  induction A with
  | add x y hx hy =>
    have h : outside (k := k) (rightAction 1 (x+y)) (leftAction 1 B) ∘ₗ (S) ∘ₗ P =
        (outside (rightAction 1 x) (leftAction 1 B) ∘ₗ (S) ∘ₗ P) +
        (outside (rightAction 1 y) (leftAction 1 B) ∘ₗ (S) ∘ₗ P) := by
      ext; simp [outside_apply,add_mul]
    have e : mixed P B (x+y) = mixed P B x + mixed P B y := by
      ext; simp only [mixed_apply,LinearMap.add_apply,add_mul,map_add]
    rw [h,e,LinearMap.comp_add,map_add,map_add,hx,hy]
  | tmul f g =>
    induction B with
    | add x y hx hy =>
      have h : outside (k := k) (rightAction 1 (f ⊗ₜ[k] g)) (leftAction 1 (x+y)) ∘ₗ (S) ∘ₗ P =
          (outside (rightAction 1 (f ⊗ₜ[k] g)) (leftAction 1 x) ∘ₗ (S) ∘ₗ P) +
          (outside (rightAction 1 (f ⊗ₜ[k] g)) (leftAction 1 y) ∘ₗ (S) ∘ₗ P) := by
        ext; simp [outside_apply,mul_add]
      have e : mixed P (x+y) (f ⊗ₜ[k] g) =
          mixed P x (f ⊗ₜ[k] g) + mixed P y (f ⊗ₜ[k] g) := by
        ext; simp only [mixed_apply,LinearMap.add_apply,mul_add,map_add]
      rw [h,e,LinearMap.comp_add,map_add,map_add,hx,hy]
    | tmul d e =>
      let u : H →ₗ[k] H := outside f e
      let v : H →ₗ[k] H := outside ((S) g) ((S) d) ∘ₗ (S) ∘ₗ P
      refine Eq.trans ?_ ((LinearMap.trace_mul_comm k u v).trans ?_)
      · apply congrArg (LinearMap.trace k H)
        ext
        simp [u,v,outside_apply,mul_assoc]
      · apply congrArg (LinearMap.trace k H)
        ext
        simp [u,v,outside_apply,mixed_tmul,antipode_mul_antidistrib,mul_assoc]

theorem antipode_power_zero :
    (S) ∘ₗ power k H 0 = power k H 0 := by
  ext x
  change (S) (power k H 0 x) = _
  have e : power k H 0 x = algebraMap k H (counit (R := k) x) := by
    unfold power
    rw [pow_zero]
    rfl
  rw [e,Algebra.algebraMap_eq_smul_one,map_smul,antipode_one]

variable [FiniteDimensional k H]

/-- All positive degrees, over any field. The parameter n denotes degree n+1. -/
theorem twist {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J) (n : ℕ) :
    letI := TwistedBy.hopfAlgebra hJ
    letI : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
    traceIndicator k (TwistedBy J) n = traceIndicator k H n := by
  let := TwistedBy.hopfAlgebra hJ
  let : FiniteDimensional k (TwistedBy J) := inferInstanceAs (FiniteDimensional k H)
  cases n with
  | zero =>
    unfold traceIndicator
    rw [antipode_power_zero,antipode_power_zero]
    rfl
  | succ n =>
    change LinearMap.trace k H
      (outside (rightAction 1 (J⁻¹).val) (leftAction 1 J.val) ∘ₗ (S) ∘ₗ
        twistedPower hJ (n+1)) = _
    rw [mixed_trace,mixed_power]
    rfl

end CatLib.HopfIndicator

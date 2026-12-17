/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:05 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TraceZero
public import CatLib.Models.VerlindeTwo.DividedTensor
public import CatLib.Models.VerlindeTwo.Schur

/-! # Resolving arbitrary tensor words modulo negligible maps

A resolution expresses an endomorphism as a sum of maps through
alcove modules and terms invisible to quantum traces. Its existence
is inherited by retracts and by adjoining another alcove module on
the right. This avoids classifying high-weight indecomposables.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open QuantumSL2Generator Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {I J : Type} [Fintype I] [Fintype J]

inductive Resolution {q : k} (hq : IsPrimitiveRoot q 8) (A : DividedOperators k I) : Matrix I I k → Prop
  | discard {m} (h : TraceZero A.ops m) : Resolution hq A m
  | factor (a : Weight) {i : Matrix I (BasisIndex a) k} {p : Matrix (BasisIndex a) I k}
      (hi : DividedIntertwines A (dividedAction hq a) i) (hp : DividedIntertwines (dividedAction hq a) A p) :
      Resolution hq A (i * p)
  | add {m n} (hm : Resolution hq A m) (hn : Resolution hq A n) : Resolution hq A (m+n)

namespace Resolution
variable {q : k} {hq : IsPrimitiveRoot q 8} {A : DividedOperators k I} {B : DividedOperators k J}

theorem through {m : Matrix I I k} (hm : Resolution hq A m)
    {i : Matrix J I k} {p : Matrix I J k} (hi : DividedIntertwines B A i) (hp : DividedIntertwines A B p) :
    Resolution hq B (i * m * p) := by
  induction hm with
  | discard h => exact .discard (h.through hi.basic hp.basic)
  | @factor a f g hf hg =>
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (i * f)]
    exact .factor a (hi.comp hf) (hg.comp hp)
  | add _ _ u v => rw [Matrix.mul_add,Matrix.add_mul]; exact .add u v

theorem retract [DecidableEq I] [DecidableEq J] (hm : Resolution hq A 1)
    {i : Matrix J I k} {p : Matrix I J k} (hi : DividedIntertwines B A i) (hp : DividedIntertwines A B p)
    (e : i * p = 1) : Resolution hq B 1 := by
  simpa only [Matrix.mul_one,e] using hm.through hi hp

theorem single (hq : IsPrimitiveRoot q 8) (a : Weight) : Resolution hq (dividedAction hq a) 1 := by
  simpa only [Matrix.one_mul] using
    (factor (hq := hq) a (DividedIntertwines.id (dividedAction hq a)) (DividedIntertwines.id _))

theorem tensorRight [DecidableEq I] {m : Matrix I I k} (hm : Resolution hq A m)
    (b : Weight) (step : ∀ a,
      Resolution hq (DividedOperators.tensor (parameter hq) (dividedAction hq a) (dividedAction hq b)) 1) :
    Resolution hq (DividedOperators.tensor (parameter hq) A (dividedAction hq b)) (m ⊗ₖ (1 : Matrix (BasisIndex b) (BasisIndex b) k)) := by
  induction hm with
  | discard h => exact .discard (h.tensorRight (action q b))
  | @factor a i p hi hp =>
    have e := (step a).through (hi.product (DividedIntertwines.id (dividedAction hq b)) (parameter hq))
      (hp.product (DividedIntertwines.id (dividedAction hq b)) (parameter hq))
    simpa only [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using e
  | add _ _ u v => rw [add_kronecker]; exact .add u v

theorem append [DecidableEq I] (h : Resolution hq A 1)
    (b : Weight) (step : ∀ a,
      Resolution hq (DividedOperators.tensor (parameter hq) (dividedAction hq a) (dividedAction hq b)) 1) :
    Resolution hq (DividedOperators.tensor (parameter hq) A (dividedAction hq b)) 1 := by
  simpa only [one_kronecker_one] using h.tensorRight b step

/-- If a composite has zero trace through each alcove module, it
has zero trace through every resolved module. -/
theorem test {m : Matrix I I k} (hm : Resolution hq A m)
    (f : Matrix I I k) (hf : DividedIntertwines A A f)
    (small : ∀ (a : Weight) (i : Matrix I (BasisIndex a) k) (p : Matrix (BasisIndex a) I k),
      DividedIntertwines A (dividedAction hq a) i → DividedIntertwines (dividedAction hq a) A p →
      trace (action q a K * (p * f * i)) = 0) :
    trace (A.ops K * m * f) = 0 := by
  induction hm with
  | discard h => exact h f (hf.basic E).symm
  | @factor a i p hi hp =>
    rw [← Matrix.mul_assoc,hi.basic K,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
    simpa only [Matrix.mul_assoc, dividedAction] using small a i p hi hp
  | add _ _ u v => rw [Matrix.mul_add,Matrix.add_mul,trace_add,u,v,zero_add]

end Resolution
end CatLib.VerlindeTwo

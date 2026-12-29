/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TraceZero
public import CatLib.HopfAlgebra.Quantum.SL2.DividedTensor

/-! # Resolving arbitrary tensor words modulo negligible maps

A resolution expresses an endomorphism as a sum of maps through
alcove modules and terms invisible to quantum traces. Its existence
is inherited by retracts and by adjoining another alcove module on
the right. This avoids classifying high-weight indecomposables.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open QuantumSL2Generator Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {I J : Type} [Fintype I] [Fintype J]

/-- A family of based representations, for instance the irreducibles in an alcove.
The family used to resolve modules need not be the family generating the category. -/
structure Family (k : Type) where
  Label : Type
  J : Label → Type
  [finite : ∀ a, Fintype (J a)]
  [decEq : ∀ a, DecidableEq (J a)]
  act : ∀ a, DividedOperators k (J a)

attribute [instance] Family.finite Family.decEq

/-- The families detecting the trace radical have scalar endomorphisms,
no intertwiners between distinct members, and nonzero quantum dimensions. -/
structure Family.IsSchur (L : Family k) : Prop where
  schur : ∀ a m, DividedIntertwines (L.act a) (L.act a) m → ∃ r : k, m = r • 1
  disjoint : ∀ a b, a ≠ b → ∀ m, DividedIntertwines (L.act a) (L.act b) m → m = 0
  dimension : ∀ a, trace ((L.act a).ops K) ≠ 0

/-- A decomposition into channels through the given family plus terms
annihilated by the partial trace. -/
inductive Resolution (L : Family k) (A : DividedOperators k I) : Matrix I I k → Prop
  | discard {m} (h : TraceZero A.ops m) : Resolution L A m
  | factor (a : L.Label) {i : Matrix I (L.J a) k} {p : Matrix (L.J a) I k}
      (hi : DividedIntertwines A (L.act a) i) (hp : DividedIntertwines (L.act a) A p) :
      Resolution L A (i * p)
  | add {m n} (hm : Resolution L A m) (hn : Resolution L A n) : Resolution L A (m+n)

namespace Resolution
variable {L : Family k} {A : DividedOperators k I} {B : DividedOperators k J}

theorem through {m : Matrix I I k} (hm : Resolution L A m)
    {i : Matrix J I k} {p : Matrix I J k} (hi : DividedIntertwines B A i) (hp : DividedIntertwines A B p) :
    Resolution L B (i * m * p) := by
  induction hm with
  | discard h => exact .discard (h.through hi.basic hp.basic)
  | @factor a f g hf hg =>
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (i * f)]
    exact .factor a (hi.comp hf) (hg.comp hp)
  | add _ _ u v => rw [Matrix.mul_add,Matrix.add_mul]; exact .add u v

theorem retract [DecidableEq I] [DecidableEq J] (hm : Resolution L A 1)
    {i : Matrix J I k} {p : Matrix I J k} (hi : DividedIntertwines B A i) (hp : DividedIntertwines A B p)
    (e : i * p = 1) : Resolution L B 1 := by
  simpa only [Matrix.mul_one,e] using hm.through hi hp

theorem single (L : Family k) (a : L.Label) : Resolution L (L.act a) 1 := by
  simpa only [Matrix.one_mul] using
    (factor (L := L) a (DividedIntertwines.id (L.act a)) (DividedIntertwines.id _))

theorem tensorRight [DecidableEq I] [DecidableEq J] {m : Matrix I I k} (hm : Resolution L A m)
    (u : kˣ) (B : DividedOperators k J) (step : ∀ a,
      Resolution L (DividedOperators.tensor u (L.act a) B) 1) :
    Resolution L (DividedOperators.tensor u A B) (m ⊗ₖ (1 : Matrix J J k)) := by
  induction hm with
  | discard h => exact .discard (h.tensorRight B.ops)
  | @factor a i p hi hp =>
    have e := (step a).through (hi.product (DividedIntertwines.id B) u)
      (hp.product (DividedIntertwines.id B) u)
    simpa only [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using e
  | add _ _ u v => rw [add_kronecker]; exact .add u v

theorem append [DecidableEq I] [DecidableEq J] (h : Resolution L A 1)
    (u : kˣ) (B : DividedOperators k J) (step : ∀ a,
      Resolution L (DividedOperators.tensor u (L.act a) B) 1) :
    Resolution L (DividedOperators.tensor u A B) 1 := by
  simpa only [one_kronecker_one] using h.tensorRight u B step

/-- If a composite has zero trace through each alcove module, it
has zero trace through every resolved module. -/
theorem test {m : Matrix I I k} (hm : Resolution L A m)
    (f : Matrix I I k) (hf : DividedIntertwines A A f)
    (small : ∀ (a : L.Label) (i : Matrix I (L.J a) k) (p : Matrix (L.J a) I k),
      DividedIntertwines A (L.act a) i → DividedIntertwines (L.act a) A p →
      trace ((L.act a).ops K * (p * f * i)) = 0) :
    trace (A.ops K * m * f) = 0 := by
  induction hm with
  | discard h => exact h f (hf.basic E).symm
  | @factor a i p hi hp =>
    rw [← Matrix.mul_assoc,hi.basic K,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
    simpa only [Matrix.mul_assoc] using small a i p hi hp
  | add _ _ u v => rw [Matrix.mul_add,Matrix.add_mul,trace_add,u,v,zero_add]

end Resolution
end CatLib.QuantumSL2

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:47 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Resolution

/-! # Trace radical in terms of the alcove entries of a quantum intertwiner -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Resolution
open QuantumSL2Generator Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [CharZero k] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {q : k} (hq : IsPrimitiveRoot q 8)
    {A : DividedOperators k I} {B : DividedOperators k J}

omit [DecidableEq J] [CharZero k] in
theorem trace_test (hA : Resolution hq A 1) (f : Matrix I I k) (hf : DividedIntertwines A A f)
    (small : ∀ (a : Weight) (i : Matrix I (BasisIndex a) k) (p : Matrix (BasisIndex a) I k),
      DividedIntertwines A (dividedAction hq a) i →
      DividedIntertwines (dividedAction hq a) A p →
      trace (action q a K * (p * f * i)) = 0) :
    trace (A.ops K * f) = 0 := by
  simpa only [Matrix.mul_one] using hA.test f hf small

omit [DecidableEq I] [DecidableEq J] [CharZero k] in
theorem cycle {f : Matrix J I k} (hf : DividedIntertwines B A f) (g : Matrix I J k) :
    trace (A.ops K * (g * f)) = trace (B.ops K * (f * g)) := by
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← hf.basic K,Matrix.mul_assoc]

include hq in
theorem radical_iff (hA : Resolution hq A 1) (hB : Resolution hq B 1)
    {f : Matrix J I k} (hf : DividedIntertwines B A f) :
    (∀ g : Matrix I J k, DividedIntertwines A B g → trace (A.ops K * (g * f)) = 0) ↔
    ∀ (a b : Weight) (i : Matrix I (BasisIndex a) k) (p : Matrix (BasisIndex b) J k),
      DividedIntertwines A (dividedAction hq a) i →
      DividedIntertwines (dividedAction hq b) B p → p * f * i = 0 := by
  constructor
  · intro h a b i p hi hp
    have block := (hp.comp hf).comp hi
    by_cases e : b = a
    · subst b
      let m := p * f * i
      have w := h _ (hi.comp hp)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, hi.basic K, Matrix.mul_assoc, trace_mul_comm] at w
      have t : trace (action q a K * m) = 0 := by
        simpa only [m,Matrix.mul_assoc,dividedAction] using w
      have sm := schur hq a m block.basic
      rw [sm, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at t
      have z := (mul_eq_zero.mp t).resolve_right (quantumDimension_ne_zero hq a)
      change m = 0
      rw [sm,z,zero_smul]
    exact disjoint hq _ _ e _ block.basic
  · intro h g hg
    apply trace_test hq hA _ (hg.comp hf)
    intro a i p hi hp
    rw [← Matrix.mul_assoc p, Matrix.mul_assoc]
    change trace ((dividedAction hq a).ops K * (p * g * (f * i))) = 0
    rw [cycle (hf.comp hi)]
    apply trace_test hq hB _ ((hf.comp hi).comp (hp.comp hg))
    intro b j r hj hr
    rw [← Matrix.mul_assoc r, ← Matrix.mul_assoc r, h a b i r hi hr,
      Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero,trace_zero]

end CatLib.VerlindeTwo.Resolution

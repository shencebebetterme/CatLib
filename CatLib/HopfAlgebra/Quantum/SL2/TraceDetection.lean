/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:59:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Resolution

/-! # Trace radical in terms of the alcove entries of a quantum intertwiner -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Resolution
open QuantumSL2Generator Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L : Family k)
    {A : DividedOperators k I} {B : DividedOperators k J}

omit [DecidableEq J] in
theorem trace_test (hA : Resolution L A 1) (f : Matrix I I k) (hf : DividedIntertwines A A f)
    (small : ∀ (a : L.Label) (i : Matrix I (L.J a) k) (p : Matrix (L.J a) I k),
      DividedIntertwines A (L.act a) i →
      DividedIntertwines (L.act a) A p →
      trace ((L.act a).ops K * (p * f * i)) = 0) :
    trace (A.ops K * f) = 0 := by
  simpa only [Matrix.mul_one] using hA.test f hf small

omit [DecidableEq I] [DecidableEq J] in
theorem cycle {f : Matrix J I k} (hf : DividedIntertwines B A f) (g : Matrix I J k) :
    trace (A.ops K * (g * f)) = trace (B.ops K * (f * g)) := by
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← hf.basic K,Matrix.mul_assoc]

theorem radical_iff (s : L.IsSchur) (hA : Resolution L A 1) (hB : Resolution L B 1)
    {f : Matrix J I k} (hf : DividedIntertwines B A f) :
    (∀ g : Matrix I J k, DividedIntertwines A B g → trace (A.ops K * (g * f)) = 0) ↔
    ∀ (a b : L.Label) (i : Matrix I (L.J a) k) (p : Matrix (L.J b) J k),
      DividedIntertwines A (L.act a) i →
      DividedIntertwines (L.act b) B p → p * f * i = 0 := by
  constructor
  · intro h a b i p hi hp
    have block := (hp.comp hf).comp hi
    by_cases e : b = a
    · subst b
      let m := p * f * i
      have w := h _ (hi.comp hp)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, hi.basic K, Matrix.mul_assoc, trace_mul_comm] at w
      have t : trace ((L.act a).ops K * m) = 0 := by
        simpa only [m,Matrix.mul_assoc] using w
      obtain ⟨r, sm⟩ := s.schur a m block
      rw [sm, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at t
      have z := (mul_eq_zero.mp t).resolve_right (s.dimension a)
      change m = 0
      rw [sm,z,zero_smul]
    exact s.disjoint _ _ e _ block
  · intro h g hg
    apply trace_test L hA _ (hg.comp hf)
    intro a i p hi hp
    rw [← Matrix.mul_assoc p, Matrix.mul_assoc]
    change trace ((L.act a).ops K * (p * g * (f * i))) = 0
    rw [cycle (hf.comp hi)]
    apply trace_test L hB _ ((hf.comp hi).comp (hp.comp hg))
    intro b j r hj hr
    rw [← Matrix.mul_assoc r, ← Matrix.mul_assoc r, h a b i r hi hr,
      Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero,trace_zero]

end CatLib.QuantumSL2.Resolution

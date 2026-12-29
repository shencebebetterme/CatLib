/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:57:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TensorOperators
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Propagating negligible summands through arbitrary tensor powers

Test a discarded summand against all matrices commuting with E. This is
stronger than the usual test against all quantum intertwiners. The dual
description of a matrix by its trace pairing implements the partial
trace without a choice of coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open QuantumSL2Generator Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

def TraceZero (A : Operators k I) (r : Matrix I I k) : Prop :=
  ∀ t, t * A E = A E * t → trace (A K * r * t) = 0

namespace TraceZero
variable {A : Operators k I} {B : Operators k J} {r s : Matrix I I k}

omit [DecidableEq I] in
theorem add (h : TraceZero A r) (l : TraceZero A s) : TraceZero A (r+s) := by
  intro t ht
  rw [mul_add,add_mul,trace_add,h t ht,l t ht,zero_add]

omit [DecidableEq I] [DecidableEq J] in
theorem through (h : TraceZero A r) {i : Matrix J I k} {p : Matrix I J k}
    (hi : Intertwines B A i) (hp : Intertwines A B p) :
    TraceZero B (i * r * p) := by
  intro t ht
  have e : p*t*i * A E = A E * (p*t*i) := by
    rw [Matrix.mul_assoc,← hi E,Matrix.mul_assoc p t,← Matrix.mul_assoc t,ht,
      Matrix.mul_assoc (B E),← Matrix.mul_assoc p,← hp E]
    simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi K]
  simpa only [Matrix.mul_assoc] using
    (trace_mul_comm i (A K * (r * (p * t)))).trans (by
      simpa only [Matrix.mul_assoc] using h (p*t*i) e)

omit [DecidableEq I] in
private theorem represent (φ : Module.Dual k (Matrix I I k)) :
    ∃ t : Matrix I I k, ∀ m, φ m = trace (m*t) := by
  let d : Matrix I I k →ₗ[k] Module.Dual k (Matrix I I k) :=
    (LinearMap.mul k _).flip.compr₂ (Matrix.traceLinearMap I k k)
  have inj : Function.Injective d := by
    intro a b hab
    exact Matrix.ext_iff_trace_mul_left.mpr fun m => DFunLike.congr_fun hab m
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm)).mp inj
  obtain ⟨t,rfl⟩ := surj φ
  exact ⟨t,fun _ => rfl⟩

omit [DecidableEq I] in
theorem annihilate (h : TraceZero A r) (φ : Module.Dual k (Matrix I I k))
    (hφ : ∀ m, φ (A E * m) = φ (m * A E)) : φ (A K * r) = 0 := by
  obtain ⟨t,ht⟩ := represent φ
  rw [ht]
  apply h
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro m
  have w := hφ m
  rw [ht,ht,trace_mul_cycle,trace_mul_cycle t,Matrix.mul_assoc,Matrix.mul_assoc] at w
  exact w

/-- In the unweighted partial trace of [Δ(E),t], the two terms
arising from 1 ⊗ E cancel. The remaining terms involve K on the
second factor, giving the required weighted trace. -/
theorem tensorRight (h : TraceZero A r) (B : Operators k J) :
    TraceZero (tensor A B) (r ⊗ₖ (1 : Matrix J J k)) := by
  intro t ht
  let m : Matrix I I k →ₗ[k] Matrix J J k →ₗ[k] Matrix (I × J) (I × J) k :=
    Matrix.kroneckerBilinear
  let φ := (Matrix.traceLinearMap (I × J) k k) ∘ₗ
    ((LinearMap.mul k _).flip t ∘ₗ m.flip (B K))
  have e (x : Matrix I I k) : φ x = trace ((x ⊗ₖ B K) * t) := rfl
  have w (x : Matrix I I k) :
      tensor A B E * (x ⊗ₖ (1 : Matrix J J k)) -
        (x ⊗ₖ (1 : Matrix J J k)) * tensor A B E =
      (A E * x) ⊗ₖ B K - (x * A E) ⊗ₖ B K := by
    simp only [tensor,add_mul,mul_add,← mul_kronecker_mul,one_mul,mul_one,add_sub_add_right_eq_sub]
  rw [tensor,← mul_kronecker_mul,mul_one,← e]
  refine h.annihilate φ fun x => ?_
  rw [e,e,← sub_eq_zero,← trace_sub,← sub_mul,← w,sub_mul,trace_sub,
    trace_mul_cycle,ht,trace_mul_cycle,sub_self]

end TraceZero
end CatLib.QuantumSL2

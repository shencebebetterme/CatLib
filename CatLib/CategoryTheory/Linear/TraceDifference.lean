/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:55:58 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # A trace difference detected by a linear functional

Suppose a stable subspace is parametrized by an injection `i`. If the
induced operator on the quotient has rank one, its trace can be read off
without a choice of basis or a presentation of the quotient.
-/

@[expose] public section
namespace CatLib
open LinearMap

variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem trace_sub_of_rank_one_quotient (i : U →ₗ[k] V) (hi : Function.Injective i)
    (A : Module.End k V) (B : Module.End k U) (h : ∀ u, A (i u) = i (B u))
    (L : V →ₗ[k] k) (zero : ∀ u, L (i u) = 0) (v : V)
    (rank : ∀ x, A x - L x • v ∈ range i) :
    trace k _ A - trace k _ B = L v := by
  obtain ⟨P,hP⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  have fix (u : U) : P (i u) = u := DFunLike.congr_fun hP u
  have e : B = (P ∘ₗ A) ∘ₗ i := by
    ext u
    rw [comp_apply, comp_apply, h, fix]
  have d : A - i ∘ₗ (P ∘ₗ A) = L.smulRight (v - i (P v)) := by
    ext x
    obtain ⟨u,hu⟩ := rank x
    have eq := congrArg (fun y => y - i (P y)) hu
    simp only [fix, sub_self, map_sub, map_smul] at eq
    rw [LinearMap.sub_apply, comp_apply, comp_apply, smulRight_apply, smul_sub]
    exact sub_eq_zero.mp (by rw [eq]; abel)
  rw [e, trace_comp_comm', ← map_sub, d, trace_smulRight, map_sub, zero, sub_zero]

end CatLib

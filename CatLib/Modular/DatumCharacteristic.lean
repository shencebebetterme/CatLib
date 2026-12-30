/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:36:18 +08:00
-/
module

public import CatLib.Modular.Basic

/-! # Characteristic forced by an integral row basis

For a bundled modular datum the normalized rows form a free integral
basis inside the ring of functions on the labels. In particular the
coefficient of the vacuum distinguishes every pair of natural numbers.
This restriction is absent from the realization problem for raw matrices.
-/

@[expose] public section
namespace CatLib.ModularDatum
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] (D : ModularDatum k I)

include D in
/-- The existence of the integral row ring implies characteristic zero. -/
theorem charZero : CharZero k := by
  refine ⟨?_⟩
  intro m n h
  have e : m • D.based.basis D.vacuum = n • D.based.basis D.vacuum := by
    rw [D.vacuum_basis, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    refine Subtype.ext (funext fun i => ?_)
    simpa using h
  have q := congrArg (fun x => D.based.basis.repr x D.vacuum) e
  simp only [map_nsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at q
  simpa using q

end CatLib.ModularDatum

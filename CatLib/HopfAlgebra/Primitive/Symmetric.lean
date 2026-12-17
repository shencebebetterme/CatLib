/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:55:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Primitive.Generators
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Primitives in a symmetric algebra (EGNO Proposition 5.5.4(i)) -/

@[expose] public section
noncomputable section
namespace SymmetricAlgebra
open Coalgebra Bialgebra

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- Evaluating linear polynomials on all covectors detects their coefficients. -/
theorem ι_injective : Function.Injective (ι k V) := by
  intro x y h
  apply (Module.Free.chooseBasis k V).eval_injective
  refine LinearMap.ext fun φ => ?_
  exact (lift_ι_apply φ x).symm.trans ((congrArg (lift φ) h).trans (lift_ι_apply φ y))

theorem isPrimitiveElem_ι (x : V) : IsPrimitiveElem k (ι k V x) :=
  ⟨counit_ι k V x, (comul_ι k V x).trans (add_comm _ _)⟩

theorem adjoin_range_ι : Algebra.adjoin k (Set.range (ι k V)) = ⊤ := by
  let S := Algebra.adjoin k (Set.range (ι k V))
  apply top_unique
  intro x hx
  clear hx
  change x ∈ S
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact S.algebraMap_mem r
  | ι v => exact Algebra.subset_adjoin (Set.mem_range_self v)
  | add _ _ hx hy => exact S.add_mem hx hy
  | mul _ _ hx hy => exact S.mul_mem hx hy

variable [CharZero k]

/-- An additive polynomial in characteristic zero has degree one. Here we
specialize P(x + y) at y = x and compare the highest homogeneous terms. -/
theorem isPrimitiveElem_iff (p : SymmetricAlgebra k V) :
    IsPrimitiveElem k p ↔ ∃ x : V, ι k V x = p := by
  refine CatLib.Primitive.isPrimitiveElem_iff_mem (L := (ι k V).range) ?_ ?_
    (adjoin_range_ι k V) p
  · rintro _ ⟨x, rfl⟩
    exact isPrimitiveElem_ι k V x
  · intro x _ y _
    rw [mul_comm x y, sub_self]
    exact Submodule.zero_mem _

/-- The inclusion identifies V linearly with the entire primitive subspace. -/
def primitiveEquiv : V ≃ₗ[k] skewPrimitive k (1 : SymmetricAlgebra k V) 1 :=
  LinearEquiv.ofBijective ((ι k V).codRestrict _ (isPrimitiveElem_ι k V))
    ⟨fun _ _ h => ι_injective k V (congrArg Subtype.val h), fun p => by
      obtain ⟨x, hx⟩ := (isPrimitiveElem_iff k V p).mp p.property
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp] theorem primitiveEquiv_apply (x : V) :
    (primitiveEquiv k V x).val = ι k V x := rfl

end SymmetricAlgebra

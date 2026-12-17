/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:47:25 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

/-! # Powers and translations of primitive elements (EGNO 5.5.5 and 5.5.7) -/

@[expose] public section
open Bialgebra Coalgebra HopfAlgebra TensorProduct

variable {k H : Type*} [Field k] [Ring H]

/-- EGNO 5.5.5 holds even for a noncommutative bialgebra: the two
summands of the coproduct of a primitive element commute. -/
theorem Bialgebra.IsPrimitiveElem.pow_char [Bialgebra k H] {x : H} (hx : IsPrimitiveElem k x)
    (p : ℕ) [Fact p.Prime] [CharP k p] : IsPrimitiveElem k (x ^ p) := by
  have : Nontrivial H := ⟨0, 1, fun h => by
    simpa using congrArg (counit (R := k)) h⟩
  have : Nontrivial (H ⊗[k] H) := ⟨0, 1, fun h => by
    simpa [Algebra.TensorProduct.one_def] using congrArg (LinearMap.mul' k H) h⟩
  have : CharP (H ⊗[k] H) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have comm : Commute (1 ⊗ₜ[k] x) (x ⊗ₜ[k] 1) := by
    simp [Commute, SemiconjBy]
  rw [isPrimitiveElem_iff_comul_eq_tmul_add_tmul, comul_pow, hx.comul_eq_tmul_add_tmul,
    add_pow_char_of_commute p comm]
  simp [Algebra.TensorProduct.tmul_pow]

namespace Coalgebra.IsSkewPrimitiveElem

/-- EGNO 5.5.7(i). The factors on either side of `x` are the inverses
of the two grouplikes. The counit condition is already part of Mathlib's
definition, and follows from the coproduct by the counit law. -/
theorem antipode_eq [HopfAlgebra k H] {g h x : H} (hx : IsSkewPrimitiveElem k g h x)
    (hh : IsGroupLikeElem k h) :
    antipode k x = -(antipode k g * x * antipode k h) := by
  have he : antipode k g * x + antipode k x * h = 0 := by
    simpa [hx.comul_eq_tmul_add_tmul, hx.counit_eq_zero] using
      mul_antipode_rTensor_comul_apply (R := k) x
  have hmul := congrArg (fun z => z * antipode k h) he
  rw [add_mul, mul_assoc (antipode k x), hh.mul_antipode_cancel, mul_one, zero_mul] at hmul
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hmul)

/-- EGNO 5.5.7(ii). Translation on both sides by grouplikes. -/
theorem translate [Bialgebra k H] {g h x a b : H} (hx : IsSkewPrimitiveElem k g h x)
    (ha : IsGroupLikeElem k a) (hb : IsGroupLikeElem k b) :
    IsSkewPrimitiveElem k (a * g * b) (a * h * b) (a * x * b) := by
  constructor
  · simp [hx.counit_eq_zero]
  · simp [hx.comul_eq_tmul_add_tmul, ha, hb, mul_add, add_mul]

end Coalgebra.IsSkewPrimitiveElem

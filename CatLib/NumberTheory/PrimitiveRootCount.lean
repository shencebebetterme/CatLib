/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:44:56 +08:00
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Cardinalities of complex root parameters as subtypes -/

@[expose] public section
namespace Complex
open Polynomial
open scoped Classical

/-- The primitive complex roots of a positive order, without an enumeration. -/
theorem natCard_isPrimitiveRoot (n : ℕ) [NeZero n] :
    Nat.card {z : ℂ // IsPrimitiveRoot z n} = n.totient := by
  let e : {z : ℂ // IsPrimitiveRoot z n} ≃ (primitiveRoots n ℂ) :=
    Equiv.subtypeEquivRight (fun _ => (mem_primitiveRoots (NeZero.pos n)).symm)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,card_primitiveRoots]

/-- The roots of a nonzero complex parameter are all distinct. -/
theorem natCard_pow_eq (n : ℕ) [NeZero n] {a : ℂ} (ha : a ≠ 0) :
    Nat.card {z : ℂ // z ^ n = a} = n := by
  let e : {z : ℂ // z ^ n = a} ≃ (nthRootsFinset n a) :=
    Equiv.subtypeEquivRight (fun _ => (mem_nthRootsFinset (NeZero.pos n) a).symm)
  have h := isPrimitiveRoot_exp n (NeZero.ne n)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,nthRootsFinset,
    ← Multiset.toFinset_eq (h.nthRoots_nodup ha), Finset.card_mk,h.card_nthRoots,
    ite_eq_left (IsAlgClosed.exists_pow_nat_eq a (NeZero.pos n))]

end Complex

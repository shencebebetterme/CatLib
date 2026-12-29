/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:35:48 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Channels
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-! # Negligibility in the truncated tensor product

It would not suffice to check the quantum dimension of the discarded
part. We write K times the complement of the channel projections as
a commutator with E. Cyclicity then annihilates its trace against
*every* intertwiner, including all tilting-module endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Weight QuantumSL2Generator Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {k : Type} [Field k] (q : k)
abbrev PairEnd (a b : Weight) (k : Type) :=
  Matrix (BasisIndex a × BasisIndex b) (BasisIndex a × BasisIndex b) k

/-- Sum of the channel idempotents on the full tensor product. -/
def retained (a b : Weight) : PairEnd a b k :=
  inc q a b vacuum * proj q a b vacuum +
  inc q a b spin * proj q a b spin +
  inc q a b vector * proj q a b vector

/-- A weight-lowering witness for each of the three products crossing
the wall. All entries outside adjacent weights vanish. -/
private def lower : Weight → Weight → ℕ → ℕ → ℕ → ℕ → k
  | spin, vector => fun
    | 0, 1, 0, 0 => q^2
    | 0, 2, 0, 1 => q-q^3
    | 0, 2, 1, 0 => q^2
    | 1, 0, 0, 0 => q^3
    | 1, 1, 0, 1 => q^3+q
    | 1, 1, 1, 0 => -1
    | 1, 2, 0, 2 => q
    | 1, 2, 1, 1 => q^3+q
    | _, _, _, _ => 0
  | vector, spin => fun
    | 0, 1, 0, 0 => q
    | 1, 0, 0, 0 => q^3
    | 1, 1, 0, 1 => q
    | 1, 1, 1, 0 => q^3+q
    | 2, 0, 0, 1 => q^2
    | 2, 0, 1, 0 => q^2-1
    | 2, 1, 1, 1 => q^2+1
    | 2, 1, 2, 0 => q^3
    | _, _, _, _ => 0
  | vector, vector => fun
    | 0, 1, 0, 0 => (q^3+q)/2
    | 0, 2, 0, 1 => q^2+1
    | 0, 2, 1, 0 => -1
    | 1, 0, 0, 0 => q^3
    | 1, 1, 0, 1 => q^3
    | 1, 2, 0, 2 => q^3+q
    | 1, 2, 1, 1 => q^2-1
    | 1, 2, 2, 0 => -q^3
    | 2, 0, 1, 0 => q^2
    | 2, 1, 0, 2 => (q^3-q)/2
    | 2, 1, 2, 0 => (q^3+q)/2
    | 2, 2, 1, 2 => q^2
    | _, _, _, _ => 0
  | _, _ => fun _ _ _ _ => 0

private def witness (a b : Weight) : PairEnd a b k :=
  Matrix.of fun i j => lower q a b i.1.val i.2.val j.1.val j.2.val

def quantumTrace (a b : Weight) (f : PairEnd a b k) : k := trace (pairAction q a b K * f)

variable {q} [CharZero k] (hq : IsPrimitiveRoot q 8)
include hq

private theorem commutator (a b : Weight) :
    pairAction q a b K * (1 - retained q a b) =
      pairAction q a b E * witness q a b - witness q a b * pairAction q a b E := by
  have hf := fourth hq
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨l,m⟩
  rw [pairAction_K_torus, Matrix.diagonal_mul]
  -- Each term of Δ(E) is diagonal in one of the two factors.
  -- Contract that index while the other still ranges over an arbitrary basis.
  simp [pairAction, QuantumSL2.tensor, Matrix.add_mul, Matrix.mul_add, Matrix.mul_apply,
    Fintype.sum_prod_type, action_K_torus, Matrix.one_apply, Matrix.diagonal_apply]
  -- Drop absent channels before expanding the sums. Then specialize the
  -- inclusion one row at a time before computing the projection columns.
  cases a <;> cases b <;>
    simp [retained, inc_zero, channel, Fin.ext_iff] <;>
    simp [Matrix.mul_apply, BasisIndex, highest, Fin.sum_univ_succ,
      inc, proj, witness, lower, action] at i j l m ⊢ <;>
    fin_cases i <;> fin_cases j <;> simp [incEntry, torus] <;>
    fin_cases l <;> fin_cases m <;> simp [projEntry] <;> grind

/-- The resolution of the identity by the selected channels holds
modulo negligible morphisms, for every pair of alcove modules. -/
theorem complement_negligible (a b : Weight) (f : PairEnd a b k)
    (he : f * pairAction q a b E = pairAction q a b E * f) :
    quantumTrace q a b ((1 - retained q a b) * f) = 0 := by
  rw [quantumTrace, ← Matrix.mul_assoc, commutator hq, sub_mul, trace_sub,
    trace_mul_cycle, he, trace_mul_cycle, sub_self]

end CatLib.VerlindeTwo

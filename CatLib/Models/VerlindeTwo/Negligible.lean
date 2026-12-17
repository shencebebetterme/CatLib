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
set_option maxHeartbeats 9500000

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
  | spin, vector, 0, 1, 0, 0 => q^2
  | spin, vector, 0, 2, 0, 1 => q-q^3
  | spin, vector, 0, 2, 1, 0 => q^2
  | spin, vector, 1, 0, 0, 0 => q^3
  | spin, vector, 1, 1, 0, 1 => q^3+q
  | spin, vector, 1, 1, 1, 0 => -1
  | spin, vector, 1, 2, 0, 2 => q
  | spin, vector, 1, 2, 1, 1 => q^3+q
  | vector, spin, 0, 1, 0, 0 => q
  | vector, spin, 1, 0, 0, 0 => q^3
  | vector, spin, 1, 1, 0, 1 => q
  | vector, spin, 1, 1, 1, 0 => q^3+q
  | vector, spin, 2, 0, 0, 1 => q^2
  | vector, spin, 2, 0, 1, 0 => q^2-1
  | vector, spin, 2, 1, 1, 1 => q^2+1
  | vector, spin, 2, 1, 2, 0 => q^3
  | vector, vector, 0, 1, 0, 0 => (q^3+q)/2
  | vector, vector, 0, 2, 0, 1 => q^2+1
  | vector, vector, 0, 2, 1, 0 => -1
  | vector, vector, 1, 0, 0, 0 => q^3
  | vector, vector, 1, 1, 0, 1 => q^3
  | vector, vector, 1, 2, 0, 2 => q^3+q
  | vector, vector, 1, 2, 1, 1 => q^2-1
  | vector, vector, 1, 2, 2, 0 => -q^3
  | vector, vector, 2, 0, 1, 0 => q^2
  | vector, vector, 2, 1, 0, 2 => (q^3-q)/2
  | vector, vector, 2, 1, 2, 0 => (q^3+q)/2
  | vector, vector, 2, 2, 1, 2 => q^2
  | _, _, _, _, _, _ => 0

private def witness (a b : Weight) : PairEnd a b k :=
  Matrix.of fun i j => lower q a b i.1.val i.2.val j.1.val j.2.val

def quantumTrace (a b : Weight) (f : PairEnd a b k) : k := trace (pairAction q a b K * f)

variable {q} [CharZero k] (hq : IsPrimitiveRoot q 8)
omit [CharZero k] in
private theorem pairK (a b : Weight) (m : PairEnd a b k)
    (i j : BasisIndex a × BasisIndex b) :
    (pairAction q a b K * m) i j = torus q a i.1.val * torus q b i.2.val * m i j := by
  have e (c : Weight) : action q c K =
      Matrix.diagonal (fun t : BasisIndex c => torus q c t.val) := by
    ext x y
    by_cases h : x = y <;> simp [action,h]
  rw [pairAction,e,e,diagonal_kronecker_diagonal,Matrix.diagonal_mul]

include hq

private theorem commutator (a b : Weight) :
    pairAction q a b K * (1 - retained q a b) =
      pairAction q a b E * witness q a b - witness q a b * pairAction q a b E := by
  have hf := fourth hq
  cases a <;> cases b <;> apply Matrix.ext <;> rintro ⟨i,j⟩ ⟨l,m⟩ <;>
    simp only [BasisIndex, highest] at i j l m <;>
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    rw [pairK] <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, BasisIndex, highest, Fin.sum_univ_succ,
      retained, inc, proj, incEntry, projEntry, witness, lower, pairAction, action, torus,
      Matrix.one_apply] <;> grind

/-- The resolution of the identity by the selected channels holds
modulo negligible morphisms, for every pair of alcove modules. -/
theorem complement_negligible (a b : Weight) (f : PairEnd a b k)
    (he : f * pairAction q a b E = pairAction q a b E * f) :
    quantumTrace q a b ((1 - retained q a b) * f) = 0 := by
  rw [quantumTrace, ← Matrix.mul_assoc, commutator hq, sub_mul, trace_sub,
    trace_mul_cycle, he, trace_mul_cycle, sub_self]

end CatLib.VerlindeTwo

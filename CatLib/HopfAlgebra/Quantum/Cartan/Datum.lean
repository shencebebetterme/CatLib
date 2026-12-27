/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section
namespace CatLib

/-!
# Symmetrizable Cartan data

The same matrix and positive symmetrizer specify the invariant pairing for
the Yangian and the quantum Serre exponents in the Drinfeld–Jimbo presentation.
-/

namespace QuantumGroup

/-- A generalized Cartan matrix equipped with a positive integral symmetrizer. -/
structure CartanDatum (ι : Type*) where
  A : Matrix ι ι ℤ
  diag : ∀ i, A i i = 2
  offDiag_nonpos : ∀ i j, i ≠ j → A i j ≤ 0
  d : ι → ℕ
  pos : ∀ i, 0 < d i
  symm : ∀ i j, (d i : ℤ) * A i j = (d j : ℤ) * A j i

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The symmetric integer pairing `i · j = d i * a i j` of a Cartan datum; `i · i = 2 * d i`.

See more: khovanov-lauda-iii p.6
Convention: the symmetric bilinear form on the free abelian group on `I` is recorded by its values `i · j` on pairs of basis elements. -/
def pairing (i j : I) : ℤ :=
  (C.d i : ℤ) * C.A i j

/-- A Cartan datum `(I, ·)` is symmetric, in Lusztig's sense, when `i · i = 2` for all `i`,
that is when all symmetrizers `d i` are `1`.  Its form is then the Cartan matrix, which is a
symmetric generalized Cartan matrix.

See more: egno-tensor-categories p.277
See more: khovanov-lauda-iii p.6
See more: standard textbooks
Convention: the condition is on the datum, that is on the form `i · j`, as in Lusztig's definition of a symmetric Cartan datum; a datum with symmetric Cartan matrix and all `d i` equal to a number other than `1` is not symmetric in this sense. -/
def IsSymmetric : Prop :=
  ∀ i, C.d i = 1

/-- The exponent `1 - a i j` of the quantum Serre relation, as a natural number.  It is used for
`i ≠ j` only; for `i = j` the value is `0`. -/
def serreExp (i j : I) : ℕ :=
  (1 - C.A i j).toNat

end CartanDatum

end QuantumGroup

/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:48:36 +08:00
-/
import CatLib.HopfAlgebra.Descent.Quasi.FrobeniusType
import Lean.Util.CollectAxioms

/-! Scalar extension and specialization of quasi-Hopf degrees. -/

open CatLib CatLib.ScalarDescent CategoryTheory Module

universe v

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type v) [Ring H] [Algebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (Q : QuasiBialgebra k H) (h : Q.IsQuasiHopf)
    (c : Quasi.ComplexDegrees.{v} (finrank k H)) : Algebra.IsOfFrobeniusType k H :=
  Quasi.frobeniusType_of_complex c h

open Lean in
run_cmd do
  for name in [``quotient_of_span, ``Quasi.Comparison.extend_matches, ``Quasi.Comparison.spanning,
      ``Quasi.Comparison.left, ``Quasi.Comparison.right, ``Quasi.Comparison.assoc,
      ``Quasi.Comparison.lid, ``Quasi.Comparison.rid, ``Quasi.exists_data,
      ``Quasi.Data.Laws.isQuasiHopf, ``Quasi.Data.Laws.semisimple, ``Quasi.Data.link,
      ``Quasi.Comparison.append, ``Quasi.Link.left, ``Quasi.Link.onLeft,
      ``Quasi.Link.third, ``Quasi.Link.middle, ``Quasi.Link.first,
      ``Quasi.Link.counitLeft, ``Quasi.Link.counitRight, ``Quasi.Link.normalize,
      ``Quasi.Comparison.contract, ``Quasi.Comparison.triple, ``Quasi.Link.eval,
      ``Quasi.Link.coeval, ``Quasi.Link.triangle, ``Quasi.Link.triangle_inv,
      ``Quasi.Link.reflect, ``Quasi.Comparison.extend_mul, ``Quasi.Comparison.extend_anti,
      ``Quasi.Link.specialize, ``Quasi.Closed.mul_mem, ``Quasi.Fits.restrict,
      ``Quasi.Fits.laws, ``Quasi.scalar, ``Quasi.coordinates,
      ``Quasi.closed, ``Quasi.fits, ``Quasi.quotient,
      ``Quasi.model, ``Quasi.specialize, ``Quasi.degree_of_specialization,
      ``Quasi.matrix_degree_of_complex, ``Quasi.simple_degree_of_complex, ``Quasi.categorical_degree_of_complex,
      ``Quasi.frobeniusType_of_complex] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

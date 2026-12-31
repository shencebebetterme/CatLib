/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:38:27 +08:00
-/
import CatLib.HopfAlgebra.Descent.FrobeniusType
import Lean.Util.CollectAxioms

/-! Descent of Kaplansky's sixth conjecture and simple degrees. -/

open CatLib CatLib.ScalarDescent CategoryTheory Module

universe v

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (c : ComplexDegrees.{v} (finrank k H)) : Algebra.IsOfFrobeniusType k H :=
  frobeniusType_of_complex c

open Lean in
run_cmd do
  for name in [``quotient_of_units, ``MatrixQuotient.baseChange, ``MatrixQuotient.of_simple,
      ``MatrixQuotient.degree, ``quotient_of_restriction, ``DefinedOver.quotient,
      ``exists_quotient_model, ``exists_semisimple_quotient_model, ``finite_type_point,
      ``MatrixQuotient.specialize, ``degree_of_specialization, ``simple_invariant,
      ``MatrixQuotient.of_object, ``matrix_degree_of_complex, ``simple_degree_of_complex,
      ``categorical_degree_of_complex, ``frobeniusType_of_complex] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

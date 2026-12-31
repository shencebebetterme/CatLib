/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:49:51 +08:00
-/
import integrations.gln.Kaplansky
import CatLib.HopfAlgebra.Descent.Quasi.FrobeniusType
import Lean.Util.CollectAxioms

/-! # Corollary 1.3 over algebraically closed fields of characteristic zero -/

noncomputable section
namespace CatLib.Frobenius.Gln
open Module CategoryTheory ScalarDescent
set_option maxHeartbeats 440000

universe u v
variable {k : Type u} [Field k] [CharZero k] {H : Type v} [Ring H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {Q : QuasiBialgebra k H}

theorem complex_quasi_degrees (m : ℕ) : Quasi.ComplexDegrees.{v} m :=
  fun _ _ _ _ _ _ _ h X _ => Gln.corollary13_quasiHopf h X

theorem quasi_matrix_degree_dvd (h : Q.IsQuasiHopf)
    {n : ℕ} (q : MatrixQuotient k H n) (hn : 0 < n) :
    n ∣ finrank k H :=
  Quasi.matrix_degree_of_complex (complex_quasi_degrees _) h q hn

variable [IsAlgClosed k]

theorem corollary13_module_charZero (h : Q.IsQuasiHopf) (V : Type*)
    [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V] (s : IsSimpleModule H V) :
    finrank k V ∣ finrank k H :=
  Quasi.simple_degree_of_complex (complex_quasi_degrees _) h V s

theorem corollary13_charZero (h : Q.IsQuasiHopf) (X : FiniteModuleRep k H) [Simple X] :
    finrank k X.V ∣ finrank k H :=
  Quasi.categorical_degree_of_complex (complex_quasi_degrees _) h X

theorem quasiHopf_frobeniusType_charZero (h : Q.IsQuasiHopf) :
    Algebra.IsOfFrobeniusType k H :=
  Quasi.frobeniusType_of_complex (complex_quasi_degrees _) h

open Lean in
run_cmd do
  for name in [``Gln.complex_quasi_degrees, ``Gln.quasi_matrix_degree_dvd, ``Gln.corollary13_module_charZero,
      ``Gln.corollary13_charZero, ``Gln.quasiHopf_frobeniusType_charZero] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln

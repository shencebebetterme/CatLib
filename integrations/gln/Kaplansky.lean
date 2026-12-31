/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:39:25 +08:00
-/
import integrations.gln.Consequences
import CatLib.HopfAlgebra.Descent.FrobeniusType
import Lean.Util.CollectAxioms

/-! # Kaplansky's sixth conjecture in characteristic zero -/

noncomputable section
namespace CatLib.Frobenius.Gln
open Module CategoryTheory ScalarDescent
set_option maxHeartbeats 440000

universe u v
variable {k : Type u} [Field k] [CharZero k] {H : Type v} [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]

theorem complex_degrees (m : ℕ) : ComplexDegrees.{v} m :=
  fun _ _ _ _ _ _ X _ => Gln.kaplanskySixth X

/-- A split matrix quotient over any characteristic-zero field. -/
theorem matrix_degree_dvd {n : ℕ} (q : MatrixQuotient k H n) (hn : 0 < n) :
    n ∣ finrank k H :=
  matrix_degree_of_complex (complex_degrees _) q hn

variable [IsAlgClosed k]

theorem simple_degree_dvd_charZero (V : Type*) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] (s : IsSimpleModule H V) :
    finrank k V ∣ finrank k H :=
  simple_degree_of_complex (complex_degrees _) V s

theorem kaplanskySixth_charZero (X : FiniteModuleRep k H) [Simple X] :
    finrank k X.V ∣ finrank k H :=
  categorical_degree_of_complex (complex_degrees _) X

/-- Kaplansky's sixth conjecture for all finite-dimensional semisimple
Hopf algebras over algebraically closed fields of characteristic zero. -/
theorem frobeniusType_charZero (k : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    (H : Type*) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] :
    Algebra.IsOfFrobeniusType k H :=
  frobeniusType_of_complex (complex_degrees _)

open Lean in
run_cmd do
  for name in [``Gln.complex_degrees, ``Gln.matrix_degree_dvd, ``Gln.simple_degree_dvd_charZero,
      ``Gln.kaplanskySixth_charZero, ``Gln.frobeniusType_charZero] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln

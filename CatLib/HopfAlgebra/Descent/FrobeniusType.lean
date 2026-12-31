/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:38:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.CategoricalDegree
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Descent of Frobenius divisibility for semisimple Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000

open CategoryTheory

universe u v
variable {k : Type u} [Field k] [CharZero k] {H : Type v} [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]

/-- Only the complex theorem in the prescribed dimension is needed. -/
def ComplexDegrees (m : ℕ) : Prop :=
  ∀ (A : Type v) [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A]
    [IsSemisimpleRing A], finrank ℂ A = m →
      ∀ X : FiniteModuleRep ℂ A, Simple X → finrank ℂ X.V ∣ finrank ℂ A

variable (c : ComplexDegrees.{v} (finrank k H))
include c

/-- Split matrix quotients give divisors in characteristic zero even
without assuming the base field algebraically closed. -/
theorem matrix_degree_of_complex {n : ℕ} (s : MatrixQuotient k H n) (hn : 0 < n) :
    n ∣ finrank k H :=
  degree_of_specialization s hn ℚ ℂ c

variable [IsAlgClosed k]

theorem simple_degree_of_complex (V : Type*) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] (s : IsSimpleModule H V) : finrank k V ∣ finrank k H := by
  obtain ⟨p,q⟩ := MatrixQuotient.of_simple (k := k) V s
  exact matrix_degree_of_complex c q p

theorem categorical_degree_of_complex (X : FiniteModuleRep k H) [Simple X] :
    finrank k X.V ∣ finrank k H := by
  obtain ⟨p,q⟩ := MatrixQuotient.of_object X
  exact matrix_degree_of_complex c q p

theorem frobeniusType_of_complex : Algebra.IsOfFrobeniusType k H :=
  fun V _ _ _ _ s => simple_degree_of_complex c V s

end CatLib.ScalarDescent

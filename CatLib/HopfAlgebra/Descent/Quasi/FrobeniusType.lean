/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:48:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.Specialize

/-! # Descent of Corollary 1.3 for semisimple quasi-Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {n : ℕ}
    {Q : QuasiBialgebra k H}

open CategoryTheory

theorem degree_of_specialization (h : Q.IsQuasiHopf) (s : MatrixQuotient k H n)
    (hn : 0 < n) (F : Type*) [Field F] [Algebra F k] (L : Type w) [Field L]
    [IsAlgClosed L] [Algebra F L]
    (g : ∀ (A : Type (max v w)) [Ring A] [Algebra L A] [FiniteDimensional L A]
      [IsSemisimpleRing A], finrank L A = finrank k H →
        ∀ P : QuasiBialgebra L A, P.IsQuasiHopf →
          ∀ X : FiniteModuleRep L A, Simple X → finrank L X.V ∣ finrank L A) :
    n ∣ finrank k H := by
  obtain ⟨A,_,_,_,_,e,q,P,t⟩ := specialize h s F L
  obtain ⟨X,i,u⟩ := q.degree hn
  rw [u,← e]
  exact g A e P t X i

def ComplexDegrees (m : ℕ) : Prop :=
  ∀ (A : Type v) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [IsSemisimpleRing A],
    finrank ℂ A = m → ∀ P : QuasiBialgebra ℂ A, P.IsQuasiHopf →
      ∀ X : FiniteModuleRep ℂ A, Simple X → finrank ℂ X.V ∣ finrank ℂ A

variable [CharZero k] (g : ComplexDegrees.{v} (finrank k H)) (h : Q.IsQuasiHopf)
include g h

theorem matrix_degree_of_complex (s : MatrixQuotient k H n) (hn : 0 < n) :
    n ∣ finrank k H :=
  degree_of_specialization h s hn ℚ ℂ g

variable [IsAlgClosed k]

theorem simple_degree_of_complex (V : Type*) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] (s : IsSimpleModule H V) : finrank k V ∣ finrank k H := by
  obtain ⟨p,q⟩ := MatrixQuotient.of_simple (k := k) V s
  exact matrix_degree_of_complex g h q p

theorem categorical_degree_of_complex (X : FiniteModuleRep k H) [Simple X] :
    finrank k X.V ∣ finrank k H := by
  obtain ⟨p,q⟩ := MatrixQuotient.of_object X
  exact matrix_degree_of_complex g h q p

theorem frobeniusType_of_complex : Algebra.IsOfFrobeniusType k H :=
  fun V _ _ _ _ s => simple_degree_of_complex g h V s

end CatLib.ScalarDescent.Quasi

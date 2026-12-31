/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:36:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.SemisimpleQuotient
public import CatLib.AlgebraicGeometry.RationalImage
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Specializing simple degrees over a common ground field -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000

universe u v w

theorem finite_type_point (F S L : Type*) [Field F] [CommRing S] [Nontrivial S]
    [Field L] [IsAlgClosed L] [Algebra F S] [Algebra.FiniteType F S] [Algebra F L] :
    Nonempty (S →ₐ[F] L) := by
  obtain ⟨y,_⟩ := Affine.exists_point_of_nonempty_open L
    (Set.univ : Set (PrimeSpectrum (L ⊗[F] S))) isOpen_univ Set.univ_nonempty
  exact ⟨(y.restrictScalars F).comp Algebra.TensorProduct.includeRight⟩

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {n : ℕ}

/-- The two fields need only share a ground field. In particular the source
field does not have to embed into the target, even abstractly. -/
theorem MatrixQuotient.specialize (s : MatrixQuotient k H n)
    (F : Type*) [Field F] [Algebra F k] (L : Type w) [Field L] [Algebra F L] [IsAlgClosed L] :
    ∃ (A : Type (max v w)) (_ : Ring A) (_ : HopfAlgebra L A) (_ : FiniteDimensional L A),
      IsSemisimpleRing A ∧ finrank L A = finrank k H ∧ MatrixQuotient L A n := by
  let b := Module.finBasis k H
  obtain ⟨S,ft,d,q,t,h,u⟩ := exists_semisimple_quotient_model b F s
  obtain ⟨j⟩ := finite_type_point F S L
  let := j.toRingHom.toAlgebra
  let := d.hopf
  let := Module.Finite.of_basis d.model.source
  let := Module.Free.of_basis d.model.source
  refine ⟨L ⊗[S] d.algebra,inferInstance,inferInstance,inferInstance,
    semisimple_specialization L t h u,?_,q.baseChange L⟩
  rw [Module.finrank_baseChange,Module.finrank_eq_card_basis d.model.source,Fintype.card_fin]

theorem degree_of_specialization (s : MatrixQuotient k H n) (hn : 0 < n)
    (F : Type*) [Field F] [Algebra F k] (L : Type w) [Field L] [Algebra F L] [IsAlgClosed L]
    (h : ∀ (A : Type (max v w)) [Ring A] [HopfAlgebra L A] [FiniteDimensional L A]
      [IsSemisimpleRing A], finrank L A = finrank k H →
        ∀ X : FiniteModuleRep L A, CategoryTheory.Simple X → finrank L X.V ∣ finrank L A) :
    n ∣ finrank k H := by
  obtain ⟨A,_,_,_,_,e,q⟩ := s.specialize F L
  obtain ⟨X,i,u⟩ := q.degree hn
  rw [u,← e]
  exact h A e X i

end CatLib.ScalarDescent

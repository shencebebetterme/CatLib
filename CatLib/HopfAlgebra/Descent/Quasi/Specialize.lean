/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:47:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.Coefficients
public import CatLib.HopfAlgebra.Descent.FrobeniusType

/-! # Specializing simple degrees of semisimple quasi-Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

universe u v w
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] {n : ℕ}
    {Q : QuasiBialgebra k H}

omit [FiniteDimensional k H] in
theorem model {ι : Type*} (b : Basis ι k H) [Finite ι] (F : Type*) [Field F] [Algebra F k]
    (h : Q.IsQuasiHopf) (s : MatrixQuotient k H n) :
    ∃ S : Subalgebra F k, Algebra.FiniteType F S ∧ ∃ c : Closed S b,
      MatrixQuotient S c.algebra n ∧ ∃ d : Data S c.algebra, d.Laws := by
  obtain ⟨D,v⟩ := exists_data Q h
  obtain ⟨t,c,f,q⟩ := ((closed F b).and ((fits F b D).and (quotient F b s))).exists
  exact ⟨coeff F t,Algebra.FiniteType.adjoin_of_finite t.finite_toSet,c,q c,f.laws c v⟩

/-- A quasi-Hopf algebra of the same dimension and with the same
prescribed matrix quotient in any algebraically closed target field. -/
theorem specialize (h : Q.IsQuasiHopf) (s : MatrixQuotient k H n)
    (F : Type*) [Field F] [Algebra F k] (L : Type w) [Field L] [IsAlgClosed L] [Algebra F L] :
    ∃ (A : Type (max v w)) (_ : Ring A) (_ : Algebra L A) (_ : FiniteDimensional L A),
      IsSemisimpleRing A ∧ finrank L A = finrank k H ∧ MatrixQuotient L A n ∧
      ∃ P : QuasiBialgebra L A, P.IsQuasiHopf := by
  let b := Module.finBasis k H
  obtain ⟨S,ft,c,q,d,v⟩ := model b F h s
  obtain ⟨j⟩ := finite_type_point F S L
  let := j.toRingHom.toAlgebra
  let e := c.compare.source
  let := Module.Finite.of_basis e
  let := Module.Free.of_basis e
  let m := Comparison.baseChange L e
  have r := (d.link m).specialize v
  refine ⟨L ⊗[S] c.algebra,inferInstance,inferInstance,inferInstance,r.semisimple,?_,
    q.baseChange L,r.quasi,r.isQuasiHopf⟩
  rw [Module.finrank_baseChange,Module.finrank_eq_card_basis e,Fintype.card_fin]

end CatLib.ScalarDescent.Quasi

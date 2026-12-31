/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:36:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.DescendQuotient

/-! # A finite type model retaining a simple degree

Include the normalized left integral, images of basis elements and
preimages of the matrix units. Every field specialization has the same
dimension, is semisimple and has the indicated matrix quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000

open Coalgebra HopfAlgebra

variable {k H ι : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Finite ι] {n : ℕ}

theorem exists_quotient_model (b : Basis ι k H) (F : Type*) [Field F] [Algebra F k] (t : H)
    (s : MatrixQuotient k H n) :
    ∃ S : Subalgebra F k, Algebra.FiniteType F S ∧ ∃ d : DefinedOver S b,
      t ∈ Submodule.span S (Set.range b) ∧ MatrixQuotient S d.algebra n := by
  obtain ⟨q,h⟩ := s
  choose a l using fun i j : Fin n => h (Matrix.single i j 1)
  let C : ι × Fin n × Fin n → k := fun z => q (b z.1) z.2.1 z.2.2
  let D : ι × Fin n × Fin n → k := fun z => b.repr (a z.2.1 z.2.2) z.1
  let X := Set.range (constants b) ∪ Set.range (b.repr t) ∪ Set.range C ∪ Set.range D
  let S := Algebra.adjoin F X
  have m (x : k) (u : x ∈ X) : x ∈ Set.range (algebraMap S k) :=
    ⟨⟨x,Algebra.subset_adjoin u⟩,rfl⟩
  have d : DefinedOver S b := definedOver_of_constants b S
    fun i => m _ (.inl (.inl (.inl (Set.mem_range_self i))))
  have finite : X.Finite := (((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)
  refine ⟨S,Algebra.FiniteType.adjoin_of_finite finite,d,
    (b.mem_span_iff_repr_mem S t).mpr (fun i => m _ (.inl (.inl (.inr (Set.mem_range_self i))))),
    d.quotient q ?_ ?_⟩
  · exact fun i j p => m _ (.inl (.inr ⟨(i,j,p),rfl⟩))
  intro i j
  exact ⟨_,(b.mem_span_iff_repr_mem S _).mpr (fun p => m _ (.inr ⟨(p,i,j),rfl⟩)),l i j⟩

theorem exists_semisimple_quotient_model [IsSemisimpleRing H]
    (b : Basis ι k H) (F : Type*) [Field F] [Algebra F k] (s : MatrixQuotient k H n) :
    ∃ S : Subalgebra F k, Algebra.FiniteType F S ∧ ∃ d : DefinedOver S b,
      letI := d.hopf
      MatrixQuotient S d.algebra n ∧
      ∃ t : d.algebra, (∀ x, x * t = counit (R := S) x • t) ∧ counit (R := S) t = 1 := by
  obtain ⟨t,h,u⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  obtain ⟨S,fg,d,m,q⟩ := exists_quotient_model b F t s
  exact ⟨S,fg,d,q,d.lift_integral h u m⟩

end CatLib.ScalarDescent

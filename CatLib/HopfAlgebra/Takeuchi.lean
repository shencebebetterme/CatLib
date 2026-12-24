/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:23:13 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleLineInd
public import CatLib.HopfAlgebra.PointedCoend
public import CatLib.HopfAlgebra.PointedUniqueness

/-! # Takeuchi's theorem for locally finite abelian categories (EGNO 1.9.15)

Apply coend reconstruction to the functor built from injective envelopes
in the ind-completion of the opposite category. For uniqueness use
`pointedCoalgebra_unique_of_presentations`. The finite case and the
resulting basic algebra are treated in `FiniteTakeuchi`.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MatrixCoefficient

universe u
variable (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [EssentiallySmall.{u} C] [LocallyFinite k C]

/-- Takeuchi's theorem over any field for which the category is split. -/
theorem exists_pointedCoalgebra_of_split (split : IsSplit k C) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : Coalgebra k A),
      IsPointedCoalgebra k A ∧ ∃ E : C ≌ FiniteRightComodule k A, E.functor.Linear k := by
  obtain ⟨F,add,lin,faith,left,right,fd,lines⟩ :=
    exists_simpleLine_functor.{u} k C split (LocallyFinite.finite_length (k := k))
  let := hasCoend F
  exact ⟨Coend F, inferInstance, inferInstance, inferInstance,
    isPointedCoalgebra_of_finrank_simple F lines, equivalence F,
    inferInstanceAs ((comparison F).Linear k)⟩

/-- EGNO 1.9.15. A locally finite abelian category over an algebraically
closed field is the category of finite comodules of a pointed coalgebra. -/
theorem exists_pointedCoalgebra [IsAlgClosed k] :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : Coalgebra k A),
      IsPointedCoalgebra k A ∧ ∃ E : C ≌ FiniteRightComodule k A, E.functor.Linear k :=
  exists_pointedCoalgebra_of_split k C (split_of_isAlgClosed C k)

/-- Every essentially small locally finite abelian category over a field
has a linear presentation by finite comodules. For nonsplit categories the
coalgebra need not be pointed. -/
theorem exists_coalgebraPresentation :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : Coalgebra k A),
      ∃ E : C ≌ FiniteRightComodule k A, E.functor.Linear k := by
  obtain ⟨F,add,lin,faith,left,right,fd,_⟩ :=
    exists_endSpace_functor.{u} k C (fun S _ => LocallyFinite.hom_finite (k := k) S S)
      (LocallyFinite.finite_length (k := k))
  let := hasCoend F
  exact ⟨Coend F, inferInstance, inferInstance, inferInstance, equivalence F,
    inferInstanceAs ((comparison F).Linear k)⟩

end CatLib

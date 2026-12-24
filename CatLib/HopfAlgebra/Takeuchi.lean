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

open scoped ModuleCat in
/-- A presentation in which the forgetful dimension on each simple is
the dimension of its endomorphism division algebra. -/
theorem exists_coalgebraPresentation_with_dimensions :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : Coalgebra k A),
      ∃ E : C ≌ FiniteRightComodule k A, E.functor.Linear k ∧
        ∀ X : C, [Simple X] →
          Module.finrank k ((E.functor ⋙ FiniteRightComodule.forget k A).obj X) =
            Module.finrank k (X ⟶ X) := by
  obtain ⟨F,add,lin,faith,left,right,fd,val⟩ :=
    exists_endSpace_functor.{u} k C (fun S _ => LocallyFinite.hom_finite (k := k) S S)
      (LocallyFinite.finite_length (k := k))
  let := hasCoend F
  exact ⟨Coend F, inferInstance, inferInstance, inferInstance, equivalence F,
    inferInstanceAs ((comparison F).Linear k), fun X _ =>
      (coaction F X).underlyingEquiv.finrank_eq.trans (val X).some.finrank_eq.symm⟩

/-- Every essentially small locally finite abelian category over a field
has a linear presentation by finite comodules. For nonsplit categories the
coalgebra need not be pointed. -/
theorem exists_coalgebraPresentation :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : Coalgebra k A),
      ∃ E : C ≌ FiniteRightComodule k A, E.functor.Linear k := by
  obtain ⟨A,a,m,c,E,lin,_⟩ := exists_coalgebraPresentation_with_dimensions k C
  exact ⟨A,a,m,c,E,lin⟩

/-- The simple dimensions determine the presenting coalgebra up to
isomorphism over the original field, without pointedness. -/
theorem coalgebra_unique_of_end_dimensions {A B : Type u}
    [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]
    (E : C ≌ FiniteRightComodule k A) (L : C ≌ FiniteRightComodule k B)
    [E.functor.Linear k] [L.functor.Linear k]
    (hE : ∀ X : C, [Simple X] →
      Module.finrank k ((E.functor ⋙ FiniteRightComodule.forget k A).obj X) =
        Module.finrank k (X ⟶ X))
    (hL : ∀ X : C, [Simple X] →
      Module.finrank k ((L.functor ⋙ FiniteRightComodule.forget k B).obj X) =
        Module.finrank k (X ⟶ X)) :
    Nonempty (A ≃ₗc[k] B) := by
  let U := FiniteRightComodule.forget k A
  let V := FiniteRightComodule.forget k B
  let F := E.functor ⋙ U
  let G := L.functor ⋙ V
  have := E.functor.additive_of_preserves_binary_products
  have := L.functor.additive_of_preserves_binary_products
  have (X : C) : FiniteDimensional k (F.obj X) := FiniteRightComodule.forget_obj_finite _
  have (X : C) : FiniteDimensional k (G.obj X) := FiniteRightComodule.forget_obj_finite _
  obtain ⟨i⟩ := simpleEnd_unique F G hE hL
  let := hasCoend F
  let := hasCoend U
  let := hasCoend V
  exact ⟨(FiniteRightComodule.coendEquiv k A).symm.trans <|
    (pushEquiv F U E (Iso.refl _)).symm.trans <|
    (pushEquiv F V L i).trans (FiniteRightComodule.coendEquiv k B)⟩

end CatLib

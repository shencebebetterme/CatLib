/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:42:06 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.LocalDeligne
public import CatLib.CategoryTheory.Abelian.DeligneDirected
public import CatLib.HopfAlgebra.Takeuchi

/-! # Deligne products of locally finite categories (EGNO 1.11.2)

The tensor coalgebra represents right exact bilinear functors, including
their natural transformations, by gluing the finite-dimensional cases.
Takeuchi's equivalence then gives the product of the original categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped TensorProduct

universe v u
variable (k : Type u) [Field k]

section Coalgebras
variable (A B : Type u) [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

/-- EGNO 1.11.2(iii), without a dimension or splitting assumption on the
coalgebras. The exterior functor uses the two original coactions. -/
def FiniteRightComodule.deligne :
    DeligneTensorProduct.{u,v} k (FiniteRightComodule k A) (FiniteRightComodule k B)
      (FiniteRightComodule k (A ⊗[k] B)) :=
  (subcoalgebraStages k A B).deligne (stage_universal k A B)

end Coalgebras

variable (C D : Type*) [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear k C] [Linear k D] [LocallyFinite k C] [LocallyFinite k D]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} D]

/-- The construction only uses algebraic closure to split the simple
objects of the two input categories. -/
theorem exists_deligneTensorProduct_of_split (c : IsSplit k C) (d : IsSplit k D) :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Abelian P) (_ : Linear k P),
      EssentiallySmall.{u} P ∧ LocallyFinite k P ∧ Nonempty (DeligneTensorProduct.{u,v} k C D P) := by
  obtain ⟨A,_,_,_,_,e,_⟩ := exists_pointedCoalgebra_of_split k C c
  obtain ⟨B,_,_,_,_,f,_⟩ := exists_pointedCoalgebra_of_split k D d
  exact ⟨FiniteRightComodule k (A ⊗[k] B), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨(FiniteRightComodule.deligne k A B).ofEquivalences e f⟩⟩

/-- EGNO 1.11.2(i). The Deligne product of two essentially small locally
finite categories over an algebraically closed field exists and is locally finite. -/
theorem exists_deligneTensorProduct [IsAlgClosed k] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Abelian P) (_ : Linear k P),
      EssentiallySmall.{u} P ∧ LocallyFinite k P ∧ Nonempty (DeligneTensorProduct.{u,v} k C D P) :=
  exists_deligneTensorProduct_of_split k C D (split_of_isAlgClosed C k) (split_of_isAlgClosed D k)

/-- López Franco, Proposition 21. Over any field, two essentially small
abelian categories with finite-dimensional Homs and finite-length objects
admit a Deligne product, again locally finite. -/
theorem exists_deligneTensorProduct_of_locallyFinite :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Abelian P) (_ : Linear k P),
      EssentiallySmall.{u} P ∧ LocallyFinite k P ∧ Nonempty (DeligneTensorProduct.{u,v} k C D P) := by
  obtain ⟨A,_,_,_,e,_⟩ := exists_coalgebraPresentation k C
  obtain ⟨B,_,_,_,f,_⟩ := exists_coalgebraPresentation k D
  exact ⟨FiniteRightComodule k (A ⊗[k] B), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨(FiniteRightComodule.deligne k A B).ofEquivalences e f⟩⟩

end CatLib

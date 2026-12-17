/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:43:11 +08:00
-/
import CatLib.TensorCategory.DeligneExistence
import CatLib.CategoryTheory.Abelian.DeligneBiexact

open CategoryTheory Limits CatLib
open scoped TensorProduct

universe u v
variable (k A B : Type u) [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

-- Arbitrary coefficient coalgebras and arbitrary target object universe.
example (E : Type v) [Category.{u} E] [Abelian E] [Linear k E] :
    (deligneRestriction k E (FiniteRightComodule.exteriorBilinear k A B)).IsEquivalence :=
  (FiniteRightComodule.deligne k A B).universal E

-- Combine (iii) and (iv) for infinite-dimensional coalgebras.
example (X X' : FiniteRightComodule k A) (Y Y' : FiniteRightComodule k B) :
    Nonempty (((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
      (FiniteRightComodule.exterior X Y ⟶ FiniteRightComodule.exterior X' Y')) :=
  ⟨(FiniteRightComodule.deligne k A B).exteriorHomEquiv X X' Y Y'⟩

example [IsAlgClosed k] (C D : Type*) [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear k C] [Linear k D] [LocallyFinite k C] [LocallyFinite k D]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} D] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Abelian P) (_ : Linear k P),
      EssentiallySmall.{u} P ∧ LocallyFinite k P ∧
        Nonempty (DeligneTensorProduct.{u,v} k C D P) :=
  exists_deligneTensorProduct k C D

#print axioms DeligneImage.ofAmbientSquare
#print axioms FiniteRightComodule.subcoalgebraStages
#print axioms FiniteRightComodule.stage_universal
#print axioms FiniteRightComodule.deligne
#print axioms exists_deligneTensorProduct_of_split
#print axioms exists_deligneTensorProduct
#print axioms exists_tensorDeligne

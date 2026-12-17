/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:57 +08:00
-/
import CatLib.CategoryTheory.Abelian.DeligneDirected
import CatLib.HopfAlgebra.ComoduleTensor.CorestrictionExterior

open CategoryTheory CatLib
open scoped ModuleCat TensorProduct

universe u v w
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

-- Every element lies in a finite-dimensional subcoalgebra.
example (a : A) : ∃ S : FiniteSubcoalgebra k A, a ∈ S.val :=
  FiniteSubcoalgebra.exists_mem k a

-- In a tensor coalgebra a single pair of stages suffices for the entire comodule.
example (X : FiniteRightComodule k (A ⊗[k] B)) :
    ∃ (S : FiniteSubcoalgebra k A) (T : FiniteSubcoalgebra k B),
      (FiniteRightComodule.corestrict (FiniteSubcoalgebra.tensorSubtype S T)).essImage X :=
  FiniteRightComodule.exists_finite_tensor_stage X

-- The abelian target of the universal property is arbitrary.
example {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {I : Type*} [SemilatticeSup I] [OrderBot I]
    {T : RightExactBilinearFunctor k C D P} (U : DeligneStages T I)
    (h : ∀ (E : Type w) [Category.{v} E] [Abelian E] [Linear k E] (i : I),
      (deligneRestriction k E (U.tensor i)).IsEquivalence) :
    DeligneTensorProduct.{v,w} k C D P :=
  U.deligne h

#print axioms RightCoaction.exterior
#print axioms FiniteRightComodule.exteriorBilinear
#print axioms FiniteRightComodule.exterior_exact_left
#print axioms FiniteRightComodule.exterior_exact_right
#print axioms FiniteSubcoalgebra.coalgebra
#print axioms FiniteSubcoalgebra.exists_mem
#print axioms FiniteSubcoalgebra.exists_le
#print axioms FiniteRightComodule.corestrict_full
#print axioms FiniteRightComodule.corestrict_essImage
#print axioms FiniteRightComodule.corestrictExterior
#print axioms FiniteRightComodule.exists_finite_stage
#print axioms FiniteRightComodule.exists_finite_tensor_stage
#print axioms DirectedGluing.glue
#print axioms DeligneStages.restriction_faithful
#print axioms DeligneStages.restriction_full
#print axioms DeligneStages.restriction_essSurj
#print axioms DeligneStages.deligne

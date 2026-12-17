/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:50:31 +08:00
-/
import CatLib.TensorCategory.Module.FiberVecEquivalence

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib CatLib.FiniteFiberFunctor
open scoped MonoidalLeftAction

universe u v w
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] (P Q : FiniteFiberFunctor k C)

#check FiniteVectorSpaces.linearEquivalenceIsoId
#check FiniteVectorSpaces.curriedAction_full
#check FiniteVectorSpaces.curriedAction_faithful
#check ModuleFunctor.transportLinear
#check Vec.equivalence
#check Vec.exact
#check Vec.indecomposable
#check Vec.nonzero
#check vecEquivalence_iff

example : FiniteAbelianCategory k (Vec P) := inferInstance
example : LinearModuleCategory C (Vec P) k := inferInstance
example : Nonempty (SimpleClass (Vec P)) := inferInstance
example (X : C) (m : Vec P) :
    (Vec.equivalence P).functor.obj (X ⊙ₗ m) =
      P.F.obj X ⊗ (Vec.equivalence P).functor.obj m := rfl

example : MonoidallyIsomorphic P.F Q.F ↔
    ∃ E : ModuleEquivalence C (Vec P) (Vec Q), E.toFunctor.Linear k :=
  vecEquivalence_iff P Q

#print axioms FiniteVectorSpaces.linearEquivalenceIsoId
#print axioms FiniteVectorSpaces.curriedAction_faithful
#print axioms FiniteVectorSpaces.curriedAction_full
#print axioms ModuleFunctor.transportLinear
#print axioms Vec.linearModuleCategory
#print axioms Vec.exact
#print axioms Vec.indecomposable
#print axioms Vec.nonzero
#print axioms vecEquivalence_iff

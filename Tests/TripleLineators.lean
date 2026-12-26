/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:10:57 +08:00
-/
import CatLib.TensorCategory.Module.TripleLeftDescent
import CatLib.TensorCategory.Module.TripleInterchange

/-! # Descent of outer lineators from pure tensors -/

open CatLib CategoryTheory MonoidalCategory MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {C D X I k : Type*} [Field k] [Category* C] [Category* D] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C X] [MonoidalRightAction D X]
    [BimoduleCategory C D X] [Abelian X] [Linear k X] (J : X ⥤ X)
    [J.LeftLinear C] [J.LeftLinear Dᴹᵒᵖ]

example (G : BalancedGenerators C D I X) (h : G.IsDense k) (hJ : rightExactLinear k X X J)
    (A : C) (B : D)
    (hA : rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (hB : rightExactLinear k X X (MonoidalRightAction.actionRight X B))
    (test : ∀ i, InterchangeAt J A (G.obj i) B) : ∀ x, InterchangeAt J A x B :=
  interchange_of_generators J G.obj h.ext hJ A B hA hB hA hB test

#print axioms BalancedGenerators.IsDense.liftIso
#print axioms leftLinearOfGenerators
#print axioms ModuleFunctor.inducedLineator_naturality
#print axioms BalancedBifunctor.tripleLineator_app
#print axioms BalancedBifunctor.tripleLineator_balance₁
#print axioms BalancedBifunctor.tripleLineator_balance₂
#print axioms BimoduleTensorProduct.exists_triple_left
#print axioms interchangeAt_of_square
#print axioms interchange_of_generators
#print axioms BalancedBifunctor.interchange_triple_pure

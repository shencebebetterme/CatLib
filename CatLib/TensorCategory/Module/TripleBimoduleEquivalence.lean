/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:10:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleEquivalence
public import CatLib.TensorCategory.Module.TripleInterchange
public import CatLib.TensorCategory.Module.TripleLeftDescent
public import CatLib.TensorCategory.Module.TripleRightDescent
public import CatLib.TensorCategory.Module.BimoduleInverse
public import CatLib.TensorCategory.Module.BimoduleTensorTarget

/-! # Comparing the two iterated bimodule tensor products

When the trilinear comparison is an equivalence, its action on generators
makes it a bimodule equivalence `J : X ≌ Y`. On pure tensors its comparison
`J(V(U(m,n),p)) ≅ S(m,W(n,p))` intertwines both outer actions and both
interior balancings. No choice of associativity for these products is
made in advance.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory Limits BalancedGenerators
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v

variable {k : Type*} [Field k] {C D E K : Type*} {M N P L R X Y : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category.{v} M] [Category.{v} N] [Category.{v} P] [Category.{v} L] [Category.{v} R] [Category.{v} X] [Category.{v} Y]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [MonoidalLeftAction C Y] [MonoidalRightAction K Y]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X] [BimoduleCategory C K Y]
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X] [Abelian Y]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X] [Linear k Y]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (V : BimoduleTensorProduct.{v,u} k C E K L P X)
    (W : BimoduleTensorProduct.{v,u} k D E K N P R)

section
variable
    (S : BimoduleTensorProduct.{v,u} k C D K M R Y)
    [∀ p : P, Projective p] [∀ e : E, PreservesFiniteColimits (MonoidalRightAction.actionRight L e)]
    [∀ e : E, (MonoidalRightAction.actionRight L e).Linear k]

local notation "gen" => BalancedGenerators.mul (BalancedGenerators.mul (single C D M) U.outer) V.outer

/-- A change of target by a bimodule equivalence identifies the two triple
products as balanced, outer-equivariant pairings. -/
theorem exists_triple_equivalence_of_isEquivalence
    (rightM : ∀ d : D, rightExactLinear k M M (MonoidalRightAction.actionRight M d))
    (rightL : ∀ e : E, rightExactLinear k L L (MonoidalRightAction.actionRight L e))
    (leftX : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (rightX : ∀ B : K, rightExactLinear k X X (MonoidalRightAction.actionRight X B))
    (leftY : ∀ A : C, rightExactLinear k Y Y (MonoidalLeftAction.actionLeft Y A))
    (rightY : ∀ B : K, rightExactLinear k Y Y (MonoidalRightAction.actionRight Y B))
    (h : (U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct).obj.IsEquivalence) :
    ∃ (T : BimoduleCategoryEquivalence C K X Y)
      (a : U.tensor.obj.tripleLeft V.tensor.obj ⋙ T.functor.toFunctor ≅
        W.tensor.obj.tripleRight S.tensor.obj),
      rightExactLinear k X Y T.functor.toFunctor ∧
      BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose T.functor) W.outer S.outer a := by
  let J := U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct
  let a := U.tripleLiftIso W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct
  have b := U.tripleLiftIso_balance₁ W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct
  have c := U.tripleLiftIso_balance₂ W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct
  obtain ⟨l,hl⟩ := U.exists_triple_left V W S rightM rightL leftX leftY J.obj J.property a b c
  obtain ⟨r,hr⟩ := U.exists_triple_right V W S rightM rightL rightX rightY J.obj J.property a b c
  let := l
  let := r
  let T : BimoduleFunctor C K X Y := {
    toModuleFunctor := ⟨J.obj⟩
    rightLinear := r
    interchange := fun A x B => interchange_of_generators J.obj (gen).obj
      (U.triple_dense V rightM rightL).ext J.property A B (leftX A) (rightX B) (leftY A) (rightY B)
      (fun i => BalancedBifunctor.interchange_triple_pure U.outer V.outer W.outer S.outer
        J.obj a hl hr A B i.1.1 i.1.2 i.2) x }
  let : T.toFunctor.IsEquivalence := h
  refine ⟨T.asEquivalence, a, J.property, hl, hr, b, ?_⟩
  intro e m n p
  have h := c e m n p
  rw [Functor.map_comp, Category.assoc] at h
  exact h
end

variable
    (S : BimoduleTensorProduct.{v,u} k C D K M R X)
    [∀ p : P, Projective p] [FiniteAbelianCategory k X]

/-- A change of target by a bimodule equivalence identifies the two triple
products as balanced, outer-equivariant pairings. -/
theorem exists_triple_equivalence
    (rightM : ∀ d : D, rightExactLinear k M M (MonoidalRightAction.actionRight M d))
    (rightL : ∀ e : E, rightExactLinear k L L (MonoidalRightAction.actionRight L e))
    (leftR : ∀ d : D, rightExactLinear k R R (MonoidalLeftAction.actionLeft R d))
    (leftX : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (rightX : ∀ B : K, rightExactLinear k X X (MonoidalRightAction.actionRight X B))
    (ss : ∀ x : X, IsFiniteSemisimple x) (split : IsSplit k X) :
    ∃ (T : BimoduleCategoryEquivalence C K X X)
      (a : U.tensor.obj.tripleLeft V.tensor.obj ⋙ T.functor.toFunctor ≅
        W.tensor.obj.tripleRight S.tensor.obj),
      BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose T.functor) W.outer S.outer a := by
  let (e : E) : PreservesFiniteColimits (MonoidalRightAction.actionRight L e) := (rightL e).1
  let (e : E) : (MonoidalRightAction.actionRight L e).Linear k := (rightL e).2
  obtain ⟨T,a,_,ha⟩ := U.exists_triple_equivalence_of_isEquivalence V W S
    rightM rightL leftX rightX leftX rightX (U.tripleLift_isEquivalence V W S leftR ss split)
  exact ⟨T,a,ha⟩

end CatLib.BimoduleTensorProduct

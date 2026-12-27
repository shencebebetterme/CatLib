/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:17:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairChange

/-!
# Constructing a balanced comparison from its inverse tensorator

The three equations are the left, right and balancing squares in the
direction of a monoidal tensorator. They suffice to recover a comparison
in the category of balanced bifunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C D E M N X : Type*} [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C X] [MonoidalRightAction E X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X]
    {M' N' X' : Type*} [Category* M'] [Category* N'] [Category* X']
    [MonoidalLeftAction C M'] [MonoidalRightAction D M']
    [MonoidalLeftAction D N'] [MonoidalRightAction E N']
    [MonoidalLeftAction C X'] [MonoidalRightAction E X']
    [BimoduleCategory C D M'] [BimoduleCategory D E N'] [BimoduleCategory C E X']
    {P : BalancedBifunctor D M N X} {Q : BalancedBifunctor D M' N' X'}
    (p : P.OuterActions C E) (q : Q.OuterActions C E)
    (F : BimoduleFunctor C D M M') (G : BimoduleFunctor D E N N') (H : BimoduleFunctor C E X X')

local notation "f" => F.toFunctor
local notation "g" => G.toFunctor
local notation "h" => H.toFunctor

def PairChange.ofInverse (i : P.toFunctor ⋙ (h) ≅ (f).prod (g) ⋙ Q.toFunctor)
    (left : ∀ T m n, (q.leftIso T ((f).obj m) ((g).obj n)).hom ≫
        (Q.first ((g).obj n)).map (μₗ (f) T m) ≫ i.inv.app (T ⊙ₗ m,n) =
      T ⊴ₗ i.inv.app (m,n) ≫ μₗ (h) T (P.toFunctor.obj (m,n)) ≫ (h).map (p.leftIso T m n).hom)
    (right : ∀ T m n, (q.rightIso ((f).obj m) ((g).obj n) T).hom ≫
        (Q.second ((f).obj m)).map (μₗ (g) (mop T) n) ≫ i.inv.app (m,n ⊙ᵣ T) =
      i.inv.app (m,n) ⊵ᵣ T ≫ μₗ (h) (mop T) (P.toFunctor.obj (m,n)) ≫ (h).map (p.rightIso m n T).hom)
    (balance : ∀ m x n, (Q.first ((g).obj n)).map (μₗ (f) (mop x) m) ≫
        i.inv.app (m ⊙ᵣ x,n) ≫ (h).map (P.balance m x n).hom =
      (Q.balance ((f).obj m) x ((g).obj n)).hom ≫ (Q.second ((f).obj m)).map (μₗ (g) x n) ≫
        i.inv.app (m,x ⊙ₗ n)) :
    PairChange p q F G H := by
  let j : Q.precompose F.asRight.toFunctor (g) ≅ P.postcompose (h) := isoMk i.symm (by
    intro m x n
    change Q.contract x (δₗ (f) (mop x) m) (μₗ (g) x n) ≫ i.inv.app (m,x ⊙ₗ n) =
      i.inv.app (m ⊙ᵣ x,n) ≫ (h).map (P.balance m x n).hom
    rw [Q.contract_eq,Category.assoc,Category.assoc,← balance,← Functor.map_comp_assoc,
      δₗ_comp_μₗ,CategoryTheory.Functor.map_id,Category.id_comp])
  refine ⟨j.symm,IsLinearIso.symm ?_⟩
  constructor
  · intro T m n
    rw [OuterActions.precompose_left,Category.assoc]
    exact left T m n
  · intro T m n
    rw [OuterActions.precompose_right,Category.assoc]
    exact right T m n

end CatLib.BalancedBifunctor

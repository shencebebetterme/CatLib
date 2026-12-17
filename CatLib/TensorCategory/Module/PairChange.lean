/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:31:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralProductInput
public import CatLib.TensorCategory.Module.BalancedLinearIso

/-! # Changes of a balanced pairing

For `H(B(m,n)) ≅ B'(F(m),G(n))`, compute the effects of the two actions,
the middle balancing, and a general contraction on the comparison map.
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
    {B : BalancedBifunctor D M N X} {B' : BalancedBifunctor D M' N' X'}
    (b : B.OuterActions C E) (b' : B'.OuterActions C E)
    (F : BimoduleFunctor C D M M') (G : BimoduleFunctor D E N N') (H : BimoduleFunctor C E X X')

/-- A comparison of two balanced pairings along three bimodule functors. -/
structure PairChange where
  i : B.postcompose H.toFunctor ≅ B'.precompose F.asRight.toFunctor G.toFunctor
  linear : IsLinearIso (b.postcompose H) (b'.precompose F G) i

namespace PairChange
variable {b b' F G H} (t : PairChange b b' F G H)
local notation "x" m:max n:max => B.toFunctor.obj (m,n)
local notation "f" m:max => F.toFunctor.obj m
local notation "g" n:max => G.toFunctor.obj n

/-- Component of the comparison at a pair of objects. -/
def app (m : M) (n : N) : H.toFunctor.obj (x m n) ≅ B'.toFunctor.obj (f m,g n) :=
  (forget.mapIso t.i).app (m,n)

@[reassoc] theorem naturality {m p : M} {n q : N} (a : m ⟶ p) (c : n ⟶ q) :
    H.toFunctor.map (B.toFunctor.map (a ×ₘ c)) ≫ (t.app p q).hom =
      (t.app m n).hom ≫ B'.toFunctor.map (F.toFunctor.map a ×ₘ G.toFunctor.map c) :=
  t.i.hom.hom.naturality (a ×ₘ c)

@[reassoc] theorem first {m p : M} (a : m ⟶ p) (n : N) :
    H.toFunctor.map ((B.first n).map a) ≫ (t.app p n).hom =
      (t.app m n).hom ≫ (B'.first (g n)).map (F.toFunctor.map a) := by
  have h := t.naturality a (𝟙 n)
  rw [G.toFunctor.map_id] at h
  exact h

@[reassoc] theorem second (m : M) {n q : N} (a : n ⟶ q) :
    H.toFunctor.map ((B.second m).map a) ≫ (t.app m q).hom =
      (t.app m n).hom ≫ (B'.second (f m)).map (G.toFunctor.map a) := by
  have h := t.naturality (𝟙 m) a
  rw [F.toFunctor.map_id] at h
  exact h

@[reassoc] theorem left (A : C) (m : M) (n : N) :
    μₗ H.toFunctor A (x m n) ≫ H.toFunctor.map (b.leftIso A m n).hom ≫ (t.app (A ⊙ₗ m) n).hom =
      A ⊴ₗ (t.app m n).hom ≫ (b'.leftIso A (f m) (g n)).hom ≫ (B'.first (g n)).map (μₗ F.toFunctor A m) := by
  have h := t.linear.left A m n
  rw [OuterActions.precompose_left] at h
  exact (Category.assoc _ _ _).symm.trans h

@[reassoc] theorem right (A : E) (m : M) (n : N) :
    μₗ H.toFunctor (mop A) (x m n) ≫ H.toFunctor.map (b.rightIso m n A).hom ≫ (t.app m (n ⊙ᵣ A)).hom =
      (t.app m n).hom ⊵ᵣ A ≫ (b'.rightIso (f m) (g n) A).hom ≫
        (B'.second (f m)).map (μₗ G.toFunctor (mop A) n) := by
  have h := t.linear.right A m n
  rw [OuterActions.precompose_right] at h
  exact (Category.assoc _ _ _).symm.trans h

@[reassoc] theorem balance (m : M) (d : D) (n : N) :
    H.toFunctor.map (B.balance m d n).hom ≫ (t.app m (d ⊙ₗ n)).hom =
      (t.app (m ⊙ᵣ d) n).hom ≫ B'.contract d (δₗ F.toFunctor (mop d) m) (μₗ G.toFunctor d n) :=
  t.i.hom.comm m d n

end PairChange
end CatLib.BalancedBifunctor

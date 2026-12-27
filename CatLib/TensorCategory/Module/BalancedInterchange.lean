/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:14:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedReflection
public import CatLib.TensorCategory.Module.BimoduleInverse

/-!
# Reflecting the bimodule interchange law

The same faithful slice as for the right lineator detects its
compatibility with the existing left lineator.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.LiftRight
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {C B D M N X M' N' X' : Type*} [Category* C] [Category* B] [Category* D]
    [MonoidalCategory C] [MonoidalCategory B] [MonoidalCategory D]
    [Category* M] [Category* N] [Category* X] [Category* M'] [Category* N'] [Category* X']
    [MonoidalLeftAction C M] [MonoidalRightAction B M] [MonoidalLeftAction B N] [MonoidalRightAction D N]
    [MonoidalLeftAction C M'] [MonoidalRightAction B M'] [MonoidalLeftAction B N'] [MonoidalRightAction D N']
    [MonoidalLeftAction C X] [MonoidalRightAction D X] [MonoidalLeftAction C X'] [MonoidalRightAction D X']
    [BimoduleCategory C B M] [BimoduleCategory B D N] [BimoduleCategory C D X]
    [BimoduleCategory C B M'] [BimoduleCategory B D N'] [BimoduleCategory C D X']
    {P : BalancedBifunctor B M N X} {Q : BalancedBifunctor B M' N' X'}
    {F : M ⥤ M'} {G : N ⥤ N'} {H : X ⥤ X'} [G.LeftLinear B] [F.LeftLinear C] [H.LeftLinear C]
    (j : LiftRight P Q F G H)
    (p : P.OuterActions C D) (q : Q.OuterActions C D)
    (left : ∀ T m n, (q.leftIso T (F.obj m) (G.obj n)).hom ≫
        (Q.first (G.obj n)).map (μₗ F T m) ≫ j.i.inv.app (T ⊙ₗ m,n) =
      T ⊴ₗ j.i.inv.app (m,n) ≫ μₗ H T (P.toFunctor.obj (m,n)) ≫ H.map (p.leftIso T m n).hom)


omit [MonoidalRightAction D X'] [BimoduleCategory C D X'] in
@[reassoc] private theorem outer (T : C) (m : M) (x : B) (n : N) :
    μₗ H T (P.toFunctor.obj (m ⊙ᵣ x,n)) ≫ H.map (p.leftIso T (m ⊙ᵣ x) n).hom ≫
        H.map ((P.first n).map (μₗ (MonoidalRightAction.actionRight M x) T m)) ≫
          H.map (P.balance (T ⊙ₗ m) x n).hom =
    T ⊴ₗ H.map (P.balance m x n).hom ≫ μₗ H T (P.toFunctor.obj (m,x ⊙ₗ n)) ≫
      H.map (p.leftIso T m (x ⊙ₗ n)).hom := by
  rw [← H.map_comp,← H.map_comp]
  erw [p.balance_left,H.map_comp,μₗ_naturality_right_assoc]
  rfl

variable (n : N) [(Q.first (G.obj n)).Faithful]
include n left

theorem commute (T : C) (m : M) (x : B) :
    μₗ (MonoidalRightAction.actionRight M' x) T (F.obj m) ≫
        μₗ F T m ⊵ᵣ x ≫ (j.t (T ⊙ₗ m) x).hom =
      T ⊴ₗ (j.t m x).hom ≫ μₗ F T (m ⊙ᵣ x) ≫
        F.map (μₗ (MonoidalRightAction.actionRight M x) T m) := by
  let L := Q.first (G.obj n)
  let f := μₗ F T m
  let a := (j.t m x).hom
  let b := (Q.balance (F.obj m) x (G.obj n)).hom
  let g := μₗ G x n
  have t : L.map (f ⊵ᵣ x) ≫ (Q.balance (F.obj (T ⊙ₗ m)) x (G.obj n)).hom =
      (Q.balance (T ⊙ₗ F.obj m) x (G.obj n)).hom ≫ (Q.first (x ⊙ₗ G.obj n)).map f :=
    (Q.balance_first f x (G.obj n)).symm
  have h : (q.leftIso T (F.obj m ⊙ᵣ x) (G.obj n)).hom ≫
      L.map (μₗ (MonoidalRightAction.actionRight M' x) T (F.obj m)) ≫
        (Q.balance (T ⊙ₗ F.obj m) x (G.obj n)).hom =
    T ⊴ₗ b ≫ (q.leftIso T (F.obj m) (x ⊙ₗ G.obj n)).hom := q.balance_left T _ _ _
  have r : (q.leftIso T (F.obj m) (x ⊙ₗ G.obj n)).hom ≫
        (Q.second (T ⊙ₗ F.obj m)).map g =
      T ⊴ₗ (Q.second (F.obj m)).map g ≫ (q.leftIso T (F.obj m) (G.obj (x ⊙ₗ n))).hom :=
    (q.left_naturality T _ g).symm
  have l : (q.leftIso T (F.obj m ⊙ᵣ x) (G.obj n)).hom ≫ L.map (T ⊴ₗ a) =
    T ⊴ₗ L.map a ≫ (q.leftIso T (F.obj (m ⊙ᵣ x)) (G.obj n)).hom := by
    let := q.leftLinear (G.obj n)
    exact (μₗ_naturality_right L T a).symm
  apply L.map_injective
  apply (cancel_mono (j.i.inv.app ((T ⊙ₗ m) ⊙ᵣ x,n) ≫ H.map (P.balance (T ⊙ₗ m) x n).hom)).mp
  apply (cancel_epi (q.leftIso T (F.obj m ⊙ᵣ x) (G.obj n)).hom).mp
  simp only [L.map_comp,Category.assoc]
  erw [j.balance,reassoc_of% t,reassoc_of% h,← Q.map_exchange_assoc,reassoc_of% r,left]
  erw [reassoc_of% l,j.first_assoc,reassoc_of% left,outer p,
    ← MonoidalLeftAction.actionHomRight_comp_assoc T (j.i.inv.app _),
    ← MonoidalLeftAction.actionHomRight_comp_assoc T (L.map a),j.balance]
  simp only [MonoidalLeftAction.actionHomRight_comp,Category.assoc]
  rfl

def bimodule : BimoduleFunctor C B M M' where
  toFunctor := F
  rightLinear := j.linear n
  interchange := j.commute p q left n

end CatLib.BalancedBifunctor.LiftRight

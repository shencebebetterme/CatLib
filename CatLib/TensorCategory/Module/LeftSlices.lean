/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:18:42 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairingDescent
public import CatLib.TensorCategory.Module.RelativeDeligneSource
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Descending the outer left action of a relative product

The one-sided versions of the comparison arguments in PairingLineators
and PairingDescent apply when the second input has no right action.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [MonoidalLeftAction D N]
    {X : Type*} {Z : Type u} [Category* X] [Category.{v} Z]
    [MonoidalLeftAction C X] [MonoidalLeftAction C Z]

/-- The left action commutes with the second input and the balancing. -/
structure LeftSlices (B : BalancedBifunctor D M N X) (C : Type*) [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C X]
    [BimoduleCategory C D M] where
  [leftLinear (n : N) : (B.first n).LeftLinear C]
  left_naturality (A : C) (m : M) {n q : N} (g : n ⟶ q) :
    A ⊴ₗ (B.second m).map g ≫ μₗ (B.first q) A m =
      μₗ (B.first n) A m ≫ (B.second (A ⊙ₗ m)).map g
  balance_left (A : C) (m : M) (d : D) (n : N) :
    μₗ (B.first n) A (m ⊙ᵣ d) ≫ (B.first n).map (μₗ (MonoidalRightAction.actionRight M d) A m) ≫
      (B.balance (A ⊙ₗ m) d n).hom =
      A ⊴ₗ (B.balance m d n).hom ≫ μₗ (B.first (d ⊙ₗ n)) A m

namespace LeftSlices
variable {B : BalancedBifunctor D M N X} {B' : BalancedBifunctor D M N Z}
    (b : B.LeftSlices C) (b' : B'.LeftSlices C)

def leftSlice (n : N) : ModuleFunctor C M X where
  toFunctor := B.first n
  linear := b.leftLinear n

abbrev leftIso (A : C) (m : M) (n : N) :=
  Functor.LeftLinear.μₗIso (b.leftSlice n).toFunctor A m

theorem left_map {m p : M} {n q : N} (a : m ⟶ p) (g : n ⟶ q) (A : C) :
    A ⊴ₗ B.toFunctor.map (a ×ₘ g) ≫ (b.leftIso A p q).hom =
      (b.leftIso A m n).hom ≫ B.toFunctor.map ((A ⊴ₗ a) ×ₘ g) := by
  let := b.leftLinear n
  have fac {m p : M} (f : m ⟶ p) :
      B.toFunctor.map (f ×ₘ g) = (B.first n).map f ≫ (B.second p).map g := by
    change _ = B.toFunctor.map (f ×ₘ 𝟙 n) ≫ B.toFunctor.map (𝟙 p ×ₘ g)
    simp [← B.toFunctor.map_comp]
  rw [fac, fac, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  erw [b.left_naturality, μₗ_naturality_right_assoc]
  rfl

theorem left_balance (m : M) (d : D) (n : N) (A : C) :
    A ⊴ₗ (B.balance m d n).hom ≫ (b.leftIso A m (d ⊙ₗ n)).hom =
      (b.leftIso A (m ⊙ᵣ d) n).hom ≫
        B.contract d (μₗ (MonoidalRightAction.actionRight M d) A m) (𝟙 (d ⊙ₗ n)) := by
  erw [contract_eq, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (b.balance_left A m d n).symm

variable (J : X ⥤ Z) (i : B.postcompose J ≅ B')
local notation "l" n:max => fun m => Iso.app (forget.mapIso i) (m,n)
local notation "x" m:max n:max => B.toFunctor.obj (m,n)
local notation "L" => MonoidalLeftAction.actionLeft X

/-- Proposed left lineator on a pure pair. -/
def pairLeft (A : C) (m : M) (n : N) : A ⊙ₗ J.obj (x m n) ≅ J.obj (A ⊙ₗ (x m n)) :=
  ModuleFunctor.inducedLineator J (b.leftSlice n) (b'.leftSlice n) (l n) A m

/-- The left lineators are natural in both variables and respect the balancing. -/
def pairLeftIso (A : C) : B.postcompose (J ⋙ MonoidalLeftAction.actionLeft Z A) ≅ B.postcompose ((L) A ⋙ J) :=
  isoMk (NatIso.ofComponents (fun y => pairLeft b b' J i A y.1 y.2) (by
    rintro ⟨m,n⟩ ⟨p,q⟩ f
    exact ModuleFunctor.inducedLineator_naturality J (b.leftSlice n) (b'.leftSlice n) (l n)
      (F' := b.leftSlice q) (G' := b'.leftSlice q) (l q) (m := m) (n := p) A _ _ _ _
      (i.hom.hom.naturality f) (i.hom.hom.naturality ((A ⊴ₗ f.1) ×ₘ f.2))
      (b.left_map f.1 f.2 A) (b'.left_map f.1 f.2 A))) (by
    intro m d n
    exact ModuleFunctor.inducedLineator_naturality J (b.leftSlice n) (b'.leftSlice n) (l n)
      (F' := b.leftSlice (d ⊙ₗ n)) (G' := b'.leftSlice (d ⊙ₗ n)) (l (d ⊙ₗ n))
      (m := m ⊙ᵣ d) (n := m) A _ _ _ _ (i.hom.comm m d n)
      (comparison_contract J i d (μₗ (MonoidalRightAction.actionRight M d) A m) (𝟙 (d ⊙ₗ n)))
      (b.left_balance m d n A) (b'.left_balance m d n A))

end LeftSlices

namespace LeftSlices
variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian X] [Abelian Z]
    [Linear k M] [Linear k N] [Linear k X] [Linear k Z]
    {T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := X) k}
    (W : T.tensor.obj.LeftSlices C)
    {V : BalancedBifunctor D M N Z} (U : V.LeftSlices C)
    (J : X ⥤ Z) (hJ : rightExactLinear k X Z J)
    (i : T.tensor.obj.postcompose J ≅ V)

local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "e" m:max n:max => Iso.app (BalancedBifunctor.forget.mapIso i) (m,n)
include hJ

/-- Descend the action of `C` from the first factor. -/
theorem exists_pair_left (left : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (left' : ∀ A : C, rightExactLinear k Z Z (MonoidalLeftAction.actionLeft Z A)) :
    ∃ l : J.LeftLinear C, letI := l; ∀ A m n,
      μₗ J A (x m n) ≫ J.map (W.leftIso A m n).hom ≫ i.hom.hom.app (A ⊙ₗ m,n) =
        A ⊴ₗ i.hom.hom.app (m,n) ≫ (U.leftIso A m n).hom := by
  choose t ht using fun A => T.exists_iso_of_rightExact
    (rightExactLinear_comp k Z hJ (left' A)) (rightExactLinear_comp k Z (left A) hJ)
    (pairLeftIso W U J i A)
  let F := W.leftSlice
  let H := U.leftSlice
  let a (n : N) : (F n).toFunctor ⋙ J ≅ (H n).toFunctor :=
    NatIso.ofComponents (fun m => e m n) (fun {_ _} f => i.hom.hom.naturality (f ×ₘ 𝟙 n))
  have h (n : N) (A : C) (m : M) :
      (t A).hom.app ((F n).toFunctor.obj m) ≫ J.map (μₗ (F n).toFunctor A m) ≫ (a n).hom.app (A ⊙ₗ m) =
        A ⊴ₗ (a n).hom.app m ≫ μₗ (H n).toFunctor A m := by
    erw [ht A m n]
    exact ModuleFunctor.inducedLineator_app J (F n) (H n) (fun m => e m n) A m
  refine ⟨leftLinearOfGenerators T.tensor.obj.toFunctor.obj T.ext_on_pairs J hJ left left' t
    (fun {_ _} f y => SliceLineator.naturality _ _ J (a y.2) t (h y.2) f y.1)
    (fun A A' y => SliceLineator.associativity _ _ J (a y.2) t (h y.2) A A' y.1)
    (fun y => SliceLineator.unit _ _ J (a y.2) t (h y.2) y.1), fun A m n => h n A m⟩

end LeftSlices
end CatLib.BalancedBifunctor

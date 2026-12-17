/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:19:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.PullbackLineators
public import CatLib.TensorCategory.Module.RelativeDeligneSource
public import CatLib.TensorCategory.Module.BimoduleCategoryEquivalence
public import CatLib.TensorCategory.Module.CentralProductSquares
public import CatLib.TensorCategory.Module.RelativeDeligneFunctor

/-! # Changing both source bimodule categories of a relative product

A balanced pairing `B` pulls back to `B(Fm,Gn)` along bimodule functors.
The two interchange squares for `F` and `G` give compatibility with the
balancing. Along linear bimodule equivalences the resulting pairing
represents `M' ⊠_D N'` with its two outer actions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace BalancedBifunctor

section
variable {D M N P : Type*} [Category* D] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory D] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    (B : BalancedBifunctor D M N P) {m p r : M} {n q s : N} (d : D)
    (f : m ⟶ p ⊙ᵣ d) (g : d ⊙ₗ n ⟶ q)

@[reassoc] theorem second_contract (b : s ⟶ n) :
    (B.second m).map b ≫ B.contract d f g = B.contract d f (d ⊴ₗ b ≫ g) := by
  have h := B.map_contract d f g (𝟙 m) b
  rw [Category.id_comp] at h
  exact h

@[reassoc] theorem contract_first (a : p ⟶ r) :
    B.contract d f g ≫ (B.first q).map a = B.contract d (f ≫ a ⊵ᵣ d) g := by
  have h := B.contract_map d f g a (𝟙 q)
  rw [Category.comp_id] at h
  exact h

end

end BalancedBifunctor
variable {C D E M N P M' N' : Type*}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N]
    [Category* P] [Category* M'] [Category* N']
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [MonoidalLeftAction D N']
    [MonoidalRightAction E N']
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [BimoduleCategory C D M'] [BimoduleCategory D E N']
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    (F : BimoduleFunctor C D M' M) (G : BimoduleFunctor D E N' N)
local notation "T" => F.toFunctor
local notation "U" => G.toFunctor
local notation "Fm" m:max => F.toFunctor.obj m
local notation "Gn" n:max => G.toFunctor.obj n
local notation "B'" => B.precompose F.asRight.toFunctor G.toFunctor

/-- The interchange law with the right lineators inverted. -/
theorem BimoduleFunctor.interchange_oplax (X : C) (m : M') (d : D) :
    μₗ T X (m ⊙ᵣ d) ≫ (T).map (μₗ (actionRight M' d) X m) ≫ δₗ T (mop d) (X ⊙ₗ m) =
      X ⊴ₗ δₗ T (mop d) m ≫ μₗ (actionRight M d) X (Fm m) ≫ μₗ T X m ⊵ᵣ d := by
  apply (cancel_epi (X ⊴ₗ μₗ T (mop d) m)).mp
  erw [← reassoc_of% F.interchange, μₗ_comp_δₗ, Category.comp_id,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_comp_δₗ,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp]

namespace BalancedBifunctor.OuterActions

/-- The outer actions on `B(Fm,Gn)` are the composites of the original
outer lineators with the images of the lineators of `F` and `G`. -/
def precompose : (B').OuterActions C E := by
  choose l hl using A.pull_left F G
  choose r hr using A.pull_right F G
  refine {
    leftLinear := l, rightLinear := r, left_naturality := ?_, right_naturality := ?_,
    interchange := ?_, balance_left := ?_, balance_right := ?_ }
  · intro X m n n' g
    erw [hl, hl, second_map, second_map, reassoc_of% A.left_naturality,
      Category.assoc, B.map_exchange]
    rfl
  · intro m m' f n Y
    erw [hr, hr, first_map, first_map, reassoc_of% A.right_naturality,
      Category.assoc, B.map_exchange]
    rfl
  · intro X m n Y
    erw [hl, hl, hr, hr, comp_actionHomLeft, Category.assoc, reassoc_of% A.right_naturality,
      A.outer_interchange_assoc, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      reassoc_of% A.left_naturality, B.map_exchange]
    rfl
  · intro X m d n
    have z (a : M') (b : N') : ((B').balance a d b).hom =
        B.contract d (δₗ T (mop d) a) (μₗ U d b) := rfl
    erw [hl, hl, first_map, z, z, Category.assoc, B.first_contract, B.first_contract,
      A.left_contract_assoc, B.contract_first, F.interchange_oplax, Category.assoc]
    rfl
  · intro m d n Y
    have z (a : M') (b : N') : ((B').balance a d b).hom =
        B.contract d (δₗ T (mop d) a) (μₗ U d b) := rfl
    erw [hr, hr, second_map, z, z, Category.assoc, B.contract_second, B.second_contract,
      A.right_contract_assoc, B.contract_second, Category.assoc, G.interchange]
    rfl

@[reassoc] theorem precompose_left (X : C) (m : M') (n : N') :
    ((A.precompose F G).leftIso X m n).hom =
      (A.leftIso X (Fm m) (Gn n)).hom ≫ (B.first (Gn n)).map (μₗ T X m) :=
  (A.pull_left F G n).choose_spec X m

@[reassoc] theorem precompose_right (m : M') (n : N') (Y : E) :
    ((A.precompose F G).rightIso m n Y).hom =
      (A.rightIso (Fm m) (Gn n) Y).hom ≫ (B.second (Fm m)).map (μₗ U (mop Y) n) :=
  (A.pull_right F G m).choose_spec n Y

end BalancedBifunctor.OuterActions

universe v u
variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian M'] [Abelian N']
    [Linear k M] [Linear k N] [Linear k P] [Linear k M'] [Linear k N']

namespace BalancedBifunctor.OuterActions
section
variable (S : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)
    (A₀ : S.tensor.obj.OuterActions C E)
    (F₀ : BimoduleFunctor C D M' M) (G₀ : BimoduleFunctor D E N' N)
    (hF : rightExactLinear k M' M F₀.toFunctor) (hG : rightExactLinear k N' N G₀.toFunctor)
local notation "W" => S.tensor.obj.precompose F₀.asRight.toFunctor G₀.toFunctor

omit [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory C E P] in
theorem mapExterior_balance (m : M') (d : D) (n : N') :
    ((S.mapExterior ⟨F₀.asRight, hF⟩ ⟨G₀.toModuleFunctor, hG⟩).obj.balance m d n).hom =
      ((W).balance m d n).hom :=
  S.mapExterior_balance ⟨F₀.asRight, hF⟩ ⟨G₀.toModuleFunctor, hG⟩ m d n

/-- The exterior product of two bimodule functors preserves both outer
actions. Its balancing agrees with simultaneous precomposition. -/
def mapExterior : (S.mapExterior ⟨F₀.asRight, hF⟩ ⟨G₀.toModuleFunctor, hG⟩).obj.OuterActions C E := by
  let H := A₀.precompose F₀ G₀
  exact {
    leftLinear := H.leftLinear
    rightLinear := H.rightLinear
    left_naturality := H.left_naturality
    right_naturality := H.right_naturality
    interchange := H.interchange
    balance_left X m d n := by
      rw [mapExterior_balance, mapExterior_balance]
      exact H.balance_left X m d n
    balance_right m d n Y := by
      rw [mapExterior_balance, mapExterior_balance]
      exact H.balance_right m d n Y }

@[reassoc] theorem mapExterior_left (X : C) (m : M') (n : N') :
    ((A₀.mapExterior S F₀ G₀ hF hG).leftIso X m n).hom =
      (A₀.leftIso X (F₀.toFunctor.obj m) (G₀.toFunctor.obj n)).hom ≫
        (S.tensor.obj.first (G₀.toFunctor.obj n)).map (μₗ F₀.toFunctor X m) :=
  A₀.precompose_left F₀ G₀ X m n

@[reassoc] theorem mapExterior_right (m : M') (n : N') (Y : E) :
    ((A₀.mapExterior S F₀ G₀ hF hG).rightIso m n Y).hom =
      (A₀.rightIso (F₀.toFunctor.obj m) (G₀.toFunctor.obj n) Y).hom ≫
        (S.tensor.obj.second (F₀.toFunctor.obj m)).map (μₗ G₀.toFunctor (mop Y) n) :=
  A₀.precompose_right F₀ G₀ m n Y
end
end BalancedBifunctor.OuterActions

/-- Pull a universal bimodule pairing back along linear bimodule equivalences
in both variables. The target and its outer actions stay fixed. -/
def BimoduleTensorProduct.ofSourceEquivalence (T₀ : BimoduleTensorProduct.{v,u} k C D E M N P)
    (F : BimoduleCategoryEquivalence C D M' M) (G : BimoduleCategoryEquivalence D E N' N)
    [F.functor.toFunctor.Linear k] [G.functor.toFunctor.Linear k] :
    BimoduleTensorProduct.{v,u} k C D E M' N' P := by
  let J : ModuleEquivalence Dᴹᵒᵖ M' M :=
    { F.functor.asRight with isEquivalence := F.toEquivalence.isEquivalence_functor }
  let K : ModuleEquivalence D N' N :=
    { G.functor.toModuleFunctor with isEquivalence := G.toEquivalence.isEquivalence_functor }
  letI : J.toFunctor.Linear k := inferInstanceAs (F.functor.toFunctor.Linear k)
  letI : K.toFunctor.Linear k := inferInstanceAs (G.functor.toFunctor.Linear k)
  exact {
    toRelativeDeligneTensorProduct := T₀.toRelativeDeligneTensorProduct.ofSourceEquivalence J K
    outer := T₀.outer.precompose F.functor G.functor }

end CatLib

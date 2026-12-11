module

public import CatLib.TensorCategory.Module.PullbackLineators
public import CatLib.TensorCategory.Module.RelativeDeligneSource
public import CatLib.TensorCategory.Module.BimoduleCategoryEquivalence
public import CatLib.TensorCategory.Module.CentralProductSquares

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

end BalancedBifunctor.OuterActions

universe v u
variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian M'] [Abelian N']
    [Linear k M] [Linear k N] [Linear k P] [Linear k M'] [Linear k N']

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

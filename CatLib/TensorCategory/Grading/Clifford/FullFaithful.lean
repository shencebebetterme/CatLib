/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:22:34 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Spread

/-! # Full faithfulness of restriction on graded module functors -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}


attribute [local instance] SubcategoryAction.left SubcategoryAction.right SubcategoryAction.submodule
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped CategoryTheory.Prod
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable [MonoidalPreadditive C] [∀ m : M, (actionRight C m).Additive]
    (s : γ.Strong) (W : GradedModule γ I M) (x : I)

variable {N : Type*} [Category* N] [Abelian N] [MonoidalLeftAction C N]
    [∀ n : N, (actionRight C n).Additive] (V : GradedModule γ I N)
local notation "A" => (γ.sector x x).obj.FullSubcategory
local notation "P₀" => (W.part x).obj
local notation "Q₀" => (V.part x).obj
local notation "P₁" => (W.part x).obj.FullSubcategory
local notation "Q₁" => (V.part x).obj.FullSubcategory

namespace GradedModule
open FreeModulePresentation Functor.OplaxLeftLinear
variable {H K : W.Graded V}
    (u : (W.restriction x V).obj H ⟶ (W.restriction x V).obj K)
local notation "R" => W.pair x
local notation "F" => H.obj.toFunctor
local notation "J" => K.obj.toFunctor

variable [MulAction.IsPretransitive G I]
include s

omit [MonoidalLeftAction C N] [∀ n : N, (actionRight C n).Additive] in
theorem on_pairs {B D : M ⥤ N} [B.Additive] {a b : B ⟶ D}
    (h : ∀ (X : C) (n : P₁), a.app (X ⊙ₗ n.obj) = b.app (X ⊙ₗ n.obj)) : a = b := by
  apply W.decomposition.nat_ext
  intro y m p
  exact (s.splitting W x y).detect h p

theorem faithful : (W.restriction x V).Faithful where
  map_injective := by
    intro H K f g h
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    have : H.obj.toFunctor.Additive :=
      rightExactFunctor_le_additiveFunctor _ _ _ H.property.1.2
    apply on_pairs s W x
    intro X n
    have a : f.hom.hom.app n.obj = g.hom.hom.app n.obj :=
      congrArg (fun t => (t.hom.hom.app n).hom) h
    apply (cancel_epi (μₗ H.obj.toFunctor X n.obj)).mp
    rw [f.hom.comm,g.hom.comm,a]

variable [∀ X : C, (actionLeft N X).Additive]

theorem equivariant (t : (F) ⟶ (J))
    (w : ∀ (X : C) (n : P₁), μₗ (F) X n.obj ≫ t.app (X ⊙ₗ n.obj) =
      X ⊴ₗ (baseMap W x V u).app n ≫ μₗ (J) X n.obj) :
    IsModuleNatTrans C t := by
  intro X n
  have : (F).Additive := rightExactFunctor_le_additiveFunctor _ _ _ H.property.1.2
  let a : (F) ⋙ actionLeft N X ⟶ actionLeft M X ⋙ (J) := {
    app q := μₗ (F) X q ≫ t.app (X ⊙ₗ q)
    naturality := by
      intro q r f
      change X ⊴ₗ (F).map f ≫ _ = _ ≫ (J).map (X ⊴ₗ f)
      rw [μₗ_naturality_right_assoc,assoc,t.naturality] }
  let b : (F) ⋙ actionLeft N X ⟶ actionLeft M X ⋙ (J) := {
    app q := X ⊴ₗ t.app q ≫ μₗ (J) X q
    naturality := by
      intro q r f
      change X ⊴ₗ (F).map f ≫ _ = _ ≫ (J).map (X ⊴ₗ f)
      rw [← assoc,← actionHomRight_comp,t.naturality,actionHomRight_comp,
        assoc,μₗ_naturality_right,assoc] }
  exact NatTrans.congr_app (on_pairs s W x (a := a) (b := b)
    (fun Y m => atPair (baseMap W x V u) t w X Y m)) n

variable (k : Type*) [Field k] [Linear k C] [Linear k M] [Linear k N]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
    [∀ m : M, (actionRight C m).Linear k] [∀ n : N, (actionRight C n).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]

include k in
theorem full : (W.restriction x V).Full where
  map_surjective := by
    intro H K f
    have : PreservesFiniteColimits H.obj.toFunctor := H.property.1.2
    have : PreservesFiniteColimits K.obj.toFunctor := K.property.1.2
    have : H.obj.toFunctor.Linear k := ModuleFunctor.linearOfAction k H.obj
    have : K.obj.toFunctor.Linear k := ModuleFunctor.linearOfAction k K.obj
    obtain ⟨a,p⟩ := (s.induction W x k).exists_natTrans_of_restriction
      («F» := H.obj.toFunctor) (G := K.obj.toFunctor) (spreadBalanced W x V f)
    have w (X : C) (n : P₁) : μₗ H.obj.toFunctor X n.obj ≫ a.app (X ⊙ₗ n.obj) =
        X ⊴ₗ (baseMap W x V f).app n ≫ μₗ K.obj.toFunctor X n.obj := by
      erw [p X n]
      exact spread_eq W x V f X n
    refine ⟨ObjectProperty.homMk ⟨a,equivariant s W x V f a w⟩,?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext n
    exact (Q₀).hom_ext (atSlice (baseMap W x V f) a w n)

end GradedModule
end CatLib.TensorGrading
